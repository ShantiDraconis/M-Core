# Exact Hilbert Gram–Schur identity

Status: classical mathematical proof; Lean formalization and kernel audit pending.
Source context: Burnol, https://arxiv.org/abs/math/0103058.

For integer m >= 1 let H_m(i,j)=1/(i+j+1), 0 <= i,j < m.
It is positive definite: for a nonzero real vector v, its quadratic form is the integral on [0,1] of the square of the nonzero polynomial sum_i v_i x^i, hence strictly positive.

The Cauchy determinant formula gives
det H_m = product_{0<=i<j<m}(j-i)^2 / product_{0<=i,j<m}(i+j+1).

By the cofactor formula, (H_m^{-1})_{00} equals the determinant of the submatrix with row and column zero deleted, divided by det H_m. Applying the same Cauchy formula to that submatrix and cancelling common factors gives
(m! (m!))/((m-1)!)^2 = m^2.
For m=1 the empty minor has determinant 1, so the identity also holds.

For m>=2 write H_m=[[1,b^T],[b,C]]. Positive definiteness implies C is invertible. The block inverse formula gives
(H_m^{-1})_{00}=1/(1-b^T C^{-1}b).
Thus the Schur complement is exactly 1/m^2, and b^T C^{-1}b=1-1/m^2.
The Schur complement tends to zero as m tends to infinity.

Dependencies: Cauchy determinant formula, cofactor inverse formula, positive definiteness of polynomial Gram matrices, block inverse formula.
No RH assumption is used. No identification of this Hilbert matrix with the arithmetic Nyman–Beurling Gram matrix is established here. In particular no upper bound on D_N and no RH terminal witness follow from this note alone.
