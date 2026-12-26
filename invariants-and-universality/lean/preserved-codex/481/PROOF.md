# A direct rank witness for §4.8.1

Fix a countable positive ordinal \(\xi\) and a ladder system \(L\). Write \(C=2^{\mathbb N}\), with its usual Polish topology and coordinatewise addition modulo two. The pinned theorem `cantor_borel_strict_pi_rank` gives a Borel \(S\subseteq C\) outside \(\Pi^0_\xi\) by diagonalizing a universal additive-rank set. To turn this into a potential-rank obstruction, we need two more steps.

## A continuous test in a bounded Friedman–Stanley degree

Write \(x\oplus y\) for addition in \(C\), and \(b+x\) for the result of adding the same bit \(b\) in every coordinate. A code for \(S\) consists of a countable ordinal \(\eta\), a subset \(K\subseteq C\), a Borel reduction of
\[
 x\,R_K\,y \quad\Longleftrightarrow\quad x\oplus y\in K
\]
to the actual \(J_\eta\), and a continuous map \(f:C\to C\) satisfying
\[
 b+f(x)\in K \quad\Longleftrightarrow\quad b=\mathbf{1}_{C\setminus S}(x).
\]
The reduction proves both equivalence and graph measurability for \(R_K\).

For clopen \(S\), take \(K=\{x:x(0)=0\}\) and \(f(x)\) the constant sequence with value \(\mathbf{1}_{C\setminus S}(x)\). Map \(x\) to the constant sequence with value \(x(0)\) for the reduction to \(J_0\).

Suppose \(S_n\) have codes \((\eta_n,K_n,f_n)\) and \(\mathbf{1}_{S_n}(x)\) is eventually \(\mathbf{1}_S(x)\) for every \(x\). Using the natural pairing function, regard \(x\) as a sequence of rows \(x_n\). For a finite \(A\subseteq\mathbb N\), let \((T_A x)_n=\mathbf{1}_A(n)+x_n\). Put
\[
 K=\{x:\exists A\text{ finite},\ \forall n,\ (T_A x)_n\in K_n\},
 \qquad f(x)_n=f_n(x).
\]
The rows where the tested bit differs from the eventual value form a finite set. This gives the required test in both directions.

Let \(a=\sup_n \eta_n\), still countable. The reductions for the rows, monotonicity, and absorption of a countable product by \(J_a\) yield a single Borel map \(g\) reducing coordinatewise \(R_{K_n}\) to \(J_a\). Enumerate the finite subsets of \(\mathbb N\) as \((A_i)\). The reduction at the new stage sends \(x\) to
\[
 (g(T_{A_i}x))_{i\in\mathbb N}.
\]
If \(D\) witnesses \(x\oplus y\in K\), match the row flip \(A\) on one side with \(A\mathbin{\triangle}D\) on the other. Conversely, any matched pair \(A,B\) yields the witness \(D=A\mathbin{\triangle}B\). Equality of the two sets of \(J_a\)-classes is exactly \(J_{a+1}\). The argument uses the actual ladder product at a limit through the public monotonicity and absorption proofs.

Clopen tests closed under pointwise eventual limits contain every Borel test. Complement commutes with these limits. Binary union commutes with a limit in either variable, so two inductions give closure under binary unions. Countable unions are limits of finite unions. Open sets are countable unions of clopen cylinders.

## Why even a measurable reduction would force the tested rank

Set \(T_x(t)=f(x)\oplus t\). Each \(T_x\) is a homeomorphism and the family is jointly continuous. For every \(x,t\),
\[
 t\,R_K\,T_x(t)\quad\Longleftrightarrow\quad x\in S.
\]
Suppose \(h\) measurably reduces \(R_K\) to a Polish equivalence graph \(Q\) of multiplicative rank \(\xi\). A countable base and the Baire property give a residual set \(D\subseteq C\) on which \(h\) is continuous. Then \(F(x,t)=(h(t),h(T_x(t)))\) is continuous on the set where \(t,T_x(t)\in D\). Every vertical section of that domain is residual.

For nonempty open \(U\subseteq C\) and a Borel set \(A\) in the target square put
\[
 N_U(A)=\{x:\{t\in U:F(x,t)\in A\}\text{ is nonmeagre}\}.
\]
This operation preserves additive rank. For open \(A\), relative continuity replaces the preimage by an open set up to a meagre error in every vertical section. Projecting that open set intersected with \(C\times U\) gives an open set. For the inductive step, with \(V\) ranging over nonempty basic open subsets of \(U\), the Baire property gives
\[
 N_U\left(\bigcup_n A_n^c\right)
 =\bigcup_{n,V}\bigl(N_V(A_n)\bigr)^c.
\]
Indeed a nonmeagre Borel complement is residual in some such \(V\), and a countable union of meagre sets is meagre. This is precisely the countable-union-of-complements constructor at the same rank.

Taking \(A=Q^c\) gives \(N_C(Q^c)=S^c\), since the membership test is independent of \(t\). Thus \(S\) would have multiplicative rank \(\xi\), a contradiction. This proves non-potentiality of \(R_K\). Its concrete reduction then proves non-potentiality of \(J_\eta\) by composition. The potential target universe is arbitrary.

## Passage to high powers

Use a compatible Polish presentation of the given standard Borel target and bound its actual graph by \(\Pi^0_\rho\). Apply the anchor at the successor of \(\max(\xi,\rho)\). Monotonicity and ladder change transport the obstruction to every sufficiently high countable stage. The maximum of the two thresholds for the two target universes suffices. At a power \(a=\omega^\beta\) the leading power equals \(a\). The closed first-leading-power characterization now converts non-reducibility to the full-fiber conclusion at that very stage. The potential-rank obstruction still holds there.
