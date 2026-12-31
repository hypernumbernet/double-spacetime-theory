# Compute & Threading Rules

When running numerical Python scripts (`numpy` / OpenBLAS / `calc/` / `verify/`):

- **Prevent OpenBLAS spin-lock contention**: OpenBLAS worker threads busy-wait at synchronization barriers. As soon as total active threads across concurrent processes exceed physical cores (`nproc`; 6 on this PC), spinning waiters preempt worker threads and throughput collapses by orders of magnitude.
- **Hard invariant**: Always keep `(concurrent Python processes) × OPENBLAS_NUM_THREADS <= nproc` (≤ 6 on this PC), and set `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, and `MKL_NUM_THREADS` explicitly whenever running multiple processes concurrently.
- **Sweet spot for `calc/dirac_hf.py` / `calc/rhf.py`** (small per-$\kappa$ matrices, ~68×68):
  - Single process: `OPENBLAS_NUM_THREADS=1` or `2` (avoid `6` — barrier overhead makes `1×6` slower than `1×2`).
  - Parallel processes: use `OPENBLAS_NUM_THREADS=1` (up to 6 processes) or `OPENBLAS_NUM_THREADS=2` (up to 3 processes) so total threads stay `<= nproc` with zero contention.
