Self-contained Lean 4.34.1 oracle proof package
===============================================

All 16 downstream oracle modules (8 Certified* dependencies + 8 paper modules)
and the 54-file Apache-2.0 OpenAI Vlasov-Maxwell subset (OAI/Analysis/VlasovMaxwell)
are included in this directory.

Option 1 (standard Lake build, fetches prebuilt Mathlib cache):
  cd lean
  lake exe cache get
  lake build

Option 2 (offline build against prebuilt Mathlib + OAI .olean trees):
  cd lean
  python3 build_all.py --lean /path/to/lean --mathlib /path/to/mathlib --oai-build /path/to/oai/build
