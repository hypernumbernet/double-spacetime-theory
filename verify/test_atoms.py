"""Element checks for hydrogen through neon.

Phase 2. NIST and ionization rows are read from ``data/``, not copied
into expected values by hand.
"""

import pytest


@pytest.mark.skip(reason="Phase 2: hydrogen through neon numerical checks")
def test_atoms_scaffold() -> None:
    """Placeholder so ``pytest`` collects the element suite."""
