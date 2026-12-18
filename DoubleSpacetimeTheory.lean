-- Category A root (Phase 3). See lean_4_python.md §Phase 3.
-- DoubleSpacetimeTheoryFull.lean imports this file and adds category B only.

-- Algebra
import DoubleSpacetimeTheory.Algebra.Biquaternion
import DoubleSpacetimeTheory.Algebra.Twisted
import DoubleSpacetimeTheory.Algebra.Cl31
import DoubleSpacetimeTheory.Algebra.DualMap
import DoubleSpacetimeTheory.Algebra.MulTable
import DoubleSpacetimeTheory.Algebra.NullRotor
import DoubleSpacetimeTheory.Algebra.PoincareMoment

-- Kinematics
import DoubleSpacetimeTheory.Kinematics.Rotors
import DoubleSpacetimeTheory.Kinematics.Sandwich
import DoubleSpacetimeTheory.Kinematics.Effective
import DoubleSpacetimeTheory.Kinematics.ThreeSphereLog
import DoubleSpacetimeTheory.Kinematics.EllipticLevel

-- Gravity (structure + paper formal proofs; galactic/cosmo stay until verify/)
import DoubleSpacetimeTheory.Gravity.RestFrame
import DoubleSpacetimeTheory.Gravity.Conformal
import DoubleSpacetimeTheory.Gravity.FourMomentum
import DoubleSpacetimeTheory.Gravity.Constitutive
import DoubleSpacetimeTheory.Gravity.Light
import DoubleSpacetimeTheory.Gravity.Clock
import DoubleSpacetimeTheory.Gravity.Continuation
import DoubleSpacetimeTheory.Gravity.Ledger
import DoubleSpacetimeTheory.Gravity.TorsionStar
import DoubleSpacetimeTheory.Gravity.Channels
import DoubleSpacetimeTheory.Gravity.Galactic
import DoubleSpacetimeTheory.Gravity.GalacticInstability
import DoubleSpacetimeTheory.Gravity.GalacticPaperVerification
import DoubleSpacetimeTheory.Gravity.CosmologicalRepulsion
import DoubleSpacetimeTheory.Gravity.CosmologicalDynamics

-- Discrete
import DoubleSpacetimeTheory.Discrete.Dirichlet
import DoubleSpacetimeTheory.Discrete.Fourier
import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Discrete.Lattice
import DoubleSpacetimeTheory.Discrete.Factorization

-- Electromagnetism
import DoubleSpacetimeTheory.Electromagnetism.Faraday
import DoubleSpacetimeTheory.Electromagnetism.TwoBody
import DoubleSpacetimeTheory.Electromagnetism.DirectAction
import DoubleSpacetimeTheory.Electromagnetism.Breit

-- Quantum (incl. PaperVerification → A)
import DoubleSpacetimeTheory.Quantum.Spinor
import DoubleSpacetimeTheory.Quantum.Entanglement
import DoubleSpacetimeTheory.Quantum.Dirac
import DoubleSpacetimeTheory.Quantum.DiracGravity
import DoubleSpacetimeTheory.Quantum.CollapseGravity
import DoubleSpacetimeTheory.Quantum.QuantumGravity
import DoubleSpacetimeTheory.Quantum.PaperVerification

-- ElectronShell structure (+ B-retained Codata/Nist deps of A)
import DoubleSpacetimeTheory.ElectronShell.Codata
import DoubleSpacetimeTheory.ElectronShell.Nist
import DoubleSpacetimeTheory.ElectronShell.ShellCalculus
import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove
import DoubleSpacetimeTheory.ElectronShell.GrooveExclusion
import DoubleSpacetimeTheory.ElectronShell.MultiBodyAndCovalent
import DoubleSpacetimeTheory.ElectronShell.AnglesAndCrystals
import DoubleSpacetimeTheory.ElectronShell.VibrationsAndThermal
import DoubleSpacetimeTheory.ElectronShell.HydrogenDipole

-- Comparison
import DoubleSpacetimeTheory.Comparison.ArithmeticTensorGeometry
