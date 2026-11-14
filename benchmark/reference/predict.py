"""Predict one plasma's energy and exterior magnetic probes from its initial parameters."""
import argparse
import csv
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


Q = Fraction
NUMBER_SCALE = 200_000_000_000
LIGHT_SPEED = 299_792_458


def read(path):
    return json.loads(path.read_text())


def midpoint(interval):
    low, high = map(Q, interval)
    return (low + high) / 2


def interpolate(values, position):
    left = min(int(position), len(values) - 2)
    offset = position - left
    return (1 - offset) * values[left] + offset * values[left + 1]


def outward(value, upper):
    rounded = float(value)
    if (upper and Q(rounded) < value) or (not upper and Q(rounded) > value):
        rounded = math.nextafter(rounded, math.inf if upper else -math.inf)
    return format(rounded, '.17g')


def append_band(row, name, center, error):
    row[name] = format(float(center), '.17g')
    row[name + '_low'] = outward(center - error, False)
    row[name + '_high'] = outward(center + error, True)


class Readout:
    """Continuous piecewise-linear outputs for the parameter box stated in the paper."""

    def __init__(self, physical_data, number, tesla, hot_fraction):
        n = number / NUMBER_SCALE
        b = tesla * 20
        f = hot_fraction
        if not (Q(1, 2) <= n <= 1 and Q(1, 2) <= b <= 1 and Q(2, 5) <= f <= Q(3, 5)):
            raise ValueError('Use 1e11–2e11 particles, 0.025–0.05 T and a hot fraction of 0.4–0.6.')
        model = read(physical_data / 'joint-inverse-01/reference.json')
        energy = physical_data / 'extended-readout-03'
        amplitudes = (n * n, n * b, b * b)
        initial = sum(w * midpoint(v) for w, v in zip(amplitudes, model['field'], strict=True))
        cold, hot = map(midpoint, model['kinetic'])
        initial += n * ((1 - f) * cold + f * hot)
        nodes = read(energy / 'flux-bands.json')['endpoint']
        self.energy = [initial + sum(w * midpoint(v) for w, v in zip(amplitudes, row, strict=True))
                       for row in nodes]
        self.energy_error = Q('0.00000416')
        performance = read(energy / 'result.json')['continuous_linear_predictions']['full']
        assert Q(performance['absolute_upper_J']) <= self.energy_error

        factors = read(physical_data / 'approximate-modes-02/calibration.json')['designs']['2']
        projection = [sum(w * Q(v) for w, v in zip(amplitudes, row, strict=True)) for row in factors['amplitudes']]
        self.change = [sum(w * Q(v) for w, v in zip(projection, row, strict=True)) / 10**6
                       for row in factors['time_uJ']]
        self.change_error = Q('0.00000176')

        source = physical_data / 'probe-precision-01'
        errors = read(source / 'result.json')['refinements'][-1]['probe']
        self.magnetic = {}
        for sign, label in [(1, 'Bz_positive_T'), (-1, 'Bz_reflected_T')]:
            values = [sign * n * midpoint(v) for v in model['probes'][str(sign)]]
            self.magnetic[label] = values, n * Q(errors[str(sign)]['upper_absolute_T'])
        assert len(self.energy) == 49 and len(self.change) == 97

    def at(self, light_mm):
        if not 0 <= light_mm <= 48:
            raise ValueError('Light travel must be within [0, 48] mm (up to 160.110765695 ps).')
        row = {'light_mm': format(float(light_mm), '.17g'),
               'time_ps': format(float(light_mm * 10**9 / LIGHT_SPEED), '.17g')}
        append_band(row, 'H_J', interpolate(self.energy, light_mm), self.energy_error)
        append_band(row, 'rank2_change_J', interpolate(self.change, 2 * light_mm), self.change_error)
        for name, (values, err) in self.magnetic.items():
            append_band(row, name, interpolate(values, light_mm), err)
        return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data', type=Path, default=Path(__file__).resolve().parent / 'data/physical')
    p.add_argument('--number', type=Q, required=True)
    p.add_argument('--tesla', type=Q, required=True)
    p.add_argument('--hot-fraction', type=Q, required=True)
    times = p.add_mutually_exclusive_group()
    times.add_argument('--time-ps', type=Q)
    times.add_argument('--light-mm', type=Q)
    args = p.parse_args()
    try:
        readout = Readout(args.data, args.number, args.tesla, args.hot_fraction)
        if args.time_ps is not None:
            points = [args.time_ps * LIGHT_SPEED / 10**9]
        elif args.light_mm is not None:
            points = [args.light_mm]
        else:
            points = map(Q, range(49))
        writer = None
        for point in points:
            row = readout.at(point)
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=row)
                writer.writeheader()
            writer.writerow(row)
    except ValueError as error:
        p.error(str(error))


if __name__ == '__main__':
    main()
