# Optimal Rerandomization under a Maximum Variance Ratio Constraint in the Gaussian Model

satoof2

**Abstract.** When the best predictor of the outcome is unknown, how much average covariate imbalance must we tolerate to control variance in every direction? Suppose the covariate mean difference follows a centered Gaussian distribution with positive definite covariance. At a fixed acceptance probability, we cap the ratio of conditional to unconditional variance for every linear contrast. We minimize the conditional expected squared norm of the mean difference over all measurable acceptance sets. Our main theorem (Theorem 1) identifies the variance ratio of the Mahalanobis ball as the feasibility threshold. Whenever feasible, the optimizer is an ellipsoid unique up to null sets, with weights $\max(\lambda_i,c)$ in whitened eigencoordinates. One scalar equation determines $c$ in the interior. We prove attainment of a dual bound without assuming symmetry and quantify the loss associated with a nonzero conditional mean. In a six-dimensional example, the minimum loss within the two-threshold family exceeded the optimum by 4.19%. In 30 calibration repetitions on one finite population, wider margins raised both the number passing the interval checks and the average loss. Differences in estimation error under synthetic potential outcomes changed sign across directions. When both potential outcomes were fixed at observed earnings, differences in root mean squared error were small. The data do not identify which rule would estimate the original treatment effect most precisely.

## 1. Average imbalance and worst-direction variance

Imagine a job training trial with two baseline measurements, earnings in each of the previous two years. If the two are highly correlated, groups can differ substantially in average earnings but usually differ little in earnings growth. A rule that minimizes total squared imbalance can therefore do little to reduce the variance of the growth contrast relative to complete randomization. Yet growth might be the better predictor of earnings after training.

When we accept only assignments with small covariate imbalances, which directions deserve priority? If the direction most predictive of the outcome is unknown, one option is to minimize average error on the original scale while capping variance in every direction. The two criteria normalize directions differently.

Select $N_T$ treated units uniformly from a fixed population of $N=N_T+N_C$ units. Standardize the covariates $W_i\in\mathbb R^d$ over all units and let $\Sigma\succ0$ be their sample covariance with denominator $N-1$. For the treated minus control mean difference $\Delta W$, complete randomization gives

$$
h=\sqrt{1/N_T+1/N_C},\qquad D=\Delta W/h,\qquad
E D=0,\qquad \operatorname{Cov}(D)=\Sigma.
$$

Consider potential outcomes $Y_i(z)=\alpha+\beta^\top W_i+z\theta$, $z\in\{0,1\}$, with a fixed common slope, constant effect and no residual. The difference in observed means $\widehat\theta$ satisfies $\widehat\theta-\theta=h\beta^\top D$ for every assignment. For an acceptance event $A$ of positive probability, set $\mu_A=E_A D$, $K_D=\operatorname{Cov}_A(D)$ and $S_D=K_D+\mu_A\mu_A^\top$. Then

$$
\operatorname{Bias}_A=h\beta^\top\mu_A,\qquad
\operatorname{Var}_A(\widehat\theta)=h^2\beta^\top K_D\beta,\qquad
\operatorname{MSE}_A(\widehat\theta)=h^2\beta^\top S_D\beta.
$$

These identities require no normality. Average the fixed-slope risks uniformly over the unit sphere before whitening. Since $E_\beta[\beta\beta^\top]=I_d/d$, the average MSE is $h^2L(A)/d$, where $L(A)=E_A\|D\|^2=\operatorname{tr}K_D+\|\mu_A\|^2$. The ratio of average MSEs relative to complete randomization is $L(A)/\operatorname{tr}\Sigma$, generally different from the average of directional ratios.

Alternatively, impose $\beta^\top\Sigma\beta=1$ to equalize unconditional variance. The largest conditional variance is $h^2V(A)$, with $V(A)=\lambda_{\max}(\Sigma^{-1/2}K_D\Sigma^{-1/2})$. For the largest MSE replace $K_D$ by $S_D$. The two criteria coincide when $\mu_A=0$. For nonzero means the variance cap alone need not give the same MSE bound.

A trace comparison alone cannot rank designs for every fixed slope. With a common residual whose group mean difference is $U$, the MSE gains the terms $E_A U^2+2h\beta^\top E_A[DU]$. Uniform improvements in estimation accuracy do not follow in the presence of residuals or heterogeneous effects.

### 1.1 Related work and the design question

Morgan and Rubin [1, Theorem 3.1] derived the common covariance reduction factor for a Mahalanobis ball under normality and equal group sizes. In their study of ridge rerandomization, Branson and Shao [2, Lemma 4.2 and Theorem 4.2] showed that larger weights on independent identically distributed nonnegative variables give weakly smaller conditional means. Section 3.2 applies this ordering to individual coordinates and proves strictness for unequal positive weights.

Liu et al. [3, Theorem 3 and Lemma 1] studied prior-averaged asymptotic variance and stated the principle of selecting the lowest losses at fixed probability. Schindl and Branson [4, Theorems 1 and 6] derived the covariance under general quadratic forms and studied the worst variance gap relative to an oracle as the acceptance probability tends to zero. In stratified experiments, Cytrynbaum [5, Proposition 3.9] bounded worst conditional bias at each accepted point and obtained the polar of a coefficient set. Taking the coefficient set to be a union of two ellipsoids gives the intersection of their polars.

Our starting point is the distinction between Euclidean and Mahalanobis balance in [4]. We fix a positive acceptance probability and specify the largest allowable fraction of variance remaining in any contrast relative to complete randomization. This criterion compares each contrast with its own baseline, so a small absolute variance can still yield a large ratio. The cap concerns variance under the entire accepted distribution. How should the weights be chosen to minimize average loss subject to that cap, and can a set outside the ellipsoidal family improve on this choice? The key is to assign positive dual multipliers only to directions attaining the cap and then verify all directions simultaneously. For asymmetric sets we apply Anderson’s inequality [6, Theorem 2.4.4] to a comparison ellipsoid and prove the strict version we need in Section 3.3.

### 1.2 Main theorem and main results

**Main theorem (Theorem 1, Section 2).** Under the centered Gaussian model, the Mahalanobis ball achieves the smallest possible maximum variance ratio at a fixed acceptance probability. For every feasible cap, a unique ellipsoid minimizes $L(A)$ over all measurable acceptance sets up to Gaussian null sets. Its weights in whitened coordinates are $\max(\lambda_i,c)$. Thus the design depends on a single weight floor. It leaves large eigenvalues unchanged and raises the smallest weights together. Section 3 proves optimality even for competitors with nonzero conditional means.

**Comparison with other rules (Proposition 2, Section 4).** For caps strictly between the maximum variance ratios of the Mahalanobis and Euclidean balls, the number of distinct covariance eigenvalues determines whether ridge or weighted-sum rules can match the optimum. Both can with two distinct eigenvalues, and neither can with three or more. The two-threshold rule cannot match the optimum anywhere in this open interval.

**Numerical results (Sections 5 and 6).** With three distinct eigenvalues in six dimensions, 1% acceptance and a cap of 0.18, the minimum feasible losses exceed the optimum by 4.19% for two thresholds, 4.32% for the weighted sum and 18.88% for ridge (Table 5.2). These gaps concern Gaussian imbalance. In the finite population, changing the slope in the outcome model could reverse the ranking by treatment effect estimation error.

## 2. Gaussian model and optimal acceptance rule

From here on assume that $D$ has exactly the $N_d(0,\Sigma)$ law, with $d\ge1$ and $\Sigma\succ0$. For an orthogonal matrix $O$, write

$$
D=O\Lambda^{1/2}\xi,\quad \xi\sim N_d(0,I_d),\qquad
\Lambda=\operatorname{diag}(\lambda_i I_{n_i})_{i=1}^k,\quad
0<\lambda_1<\cdots<\lambda_k,\quad n_i\ge1,\quad\sum_i n_i=d.
$$

Let $R_i=\|\xi_i\|^2$ be the squared length of block $i$. The squared Mahalanobis and Euclidean distances are $X=\sum_iR_i$ and $Y=\sum_i\lambda_iR_i=\|D\|^2$, respectively. We specify acceptance sets $A$ in whitened coordinates. Invertibility preserves the class of all measurable sets.

Fix $0<p<1$ and a real cap $\tau$. Write $E_A$ for expectation given acceptance and $K_A=\operatorname{Cov}_A(\xi)$ for the centered covariance. Since $u\mapsto\Lambda^{1/2}O^\top u$ is bijective, the constraint below bounds the variance ratio in every direction.

$$
\min_{A:\,P(A)=p,\,V(A)\le\tau} L(A),\qquad L(A)=E_A Y,\qquad
V(A)=\sup_{u\ne0}\frac{\operatorname{Var}_A(u^\top D)}{u^\top\Sigma u}
=\lambda_{\max}(K_A)\le\tau . \tag{1}
$$

Let $C_d$ denote the chi-square distribution function with $d$ degrees of freedom, $q=C_d^{-1}(p)$ and $m_p=C_{d+2}(q)/p$. For a lower bound $c\in[\lambda_1,\lambda_k]$ on the weights, define

$$
Q(c)=\sum_i\max(\lambda_i,c)R_i,\qquad
B(c)=\{Q(c)\le t(c)\},\quad P(B(c))=p,\qquad
M(c)=V(B(c)),\quad v_E=M(\lambda_1). \tag{2}
$$

Here $B(\lambda_1)$ is a Euclidean ball in the original coordinates and $B(\lambda_k)$ is the ball $\{X\le q\}$ in whitened coordinates.

**Theorem 1 (Optimality over all measurable sets).** Problem (1) is feasible if and only if $\tau\ge m_p$. Whenever feasible, it has a unique minimizer $B_*$ up to Gaussian null sets, given as follows.

- If $k=1$, then $v_E=m_p$ and the two balls coincide.
- If $k\ge2$, then $M$ is continuous and strictly decreasing, with $v_E>m_p$. At $\tau=m_p$ the whitened ball is the only feasible set up to null sets.
- If $m_p<\tau<v_E$, then $B_*=B(c)$ at the unique solution of $M(c)=\tau$.
- If $\tau\ge v_E$, then $B_*=B(\lambda_1)$. The cap binds at equality and is slack when $\tau>v_E$.

The minimum is $\sum_i\lambda_i E_{B_*}R_i$. The modified weights determine selection, while the original eigenvalues determine loss.

## 3. Proof of Theorem 1

### 3.1 A dual bound for centrally symmetric sets

First suppose $A=-A$. Then $E_A\xi=0$, so summing the diagonal entries in each block of $K_A\preceq\tau I_d$ gives $E_A R_i\le n_i\tau$. We use only this necessary condition, without assuming isotropy within blocks. For finite multipliers $\eta_i\ge0$, put

$$
U_\eta=\operatorname{diag}(\eta_i I_{n_i}),\quad W_\eta=\Lambda+U_\eta,\quad
Q_\eta=\xi^\top W_\eta\xi,\quad B_\eta=\{Q_\eta\le t_\eta\},\quad
P(B_\eta)=p,\quad b(\eta)=E_{B_\eta}Q_\eta-\tau\operatorname{tr}U_\eta .
$$

For a positive weighted sum of coordinate squares, fixing all but one coordinate leaves at most two solutions at each level. Thus there are no atoms. Each shell between distinct positive levels contains an open ball of positive Gaussian probability. The quantile is therefore unique, finite and positive.

Equal probabilities give $E[(\mathbf1_A-\mathbf1_{B_\eta})t_\eta]=0$. Using the sign of $Q_\eta-t_\eta$ on either side of the symmetric difference gives

$$
L(A)-b(\eta)=
\frac{E[|Q_\eta-t_\eta|\mathbf1_{A\triangle B_\eta}]}p
+\sum_i\eta_i(n_i\tau-E_A R_i). \tag{3}
$$

For a feasible set every term is nonnegative. By the null boundary, the first term vanishes exactly when $A=B_\eta$ almost surely. Thus if $B_\eta$ is feasible and every block with $\eta_i>0$ saturates its bound, it attains the lower bound and is the unique optimizer up to null sets.

### 3.2 Ordering and calibration

On an ellipsoid $\{\sum_i w_iR_i\le t\}$, individual sign flips and permutations of equally weighted coordinates preserve acceptance. The covariance is diagonal with block entries $v_i=E_A R_i/n_i$. Let $a,b$ index individual coordinates with block weights $w_a,w_b$. Of two coordinates with weights $w_a<w_b$, the lighter one has strictly larger variance. Indeed, let $u,v$ be their squared values and $A'$ the event after swapping them. Then

$$
2p E_A(u-v)=E[(u-v)(\mathbf1_A-\mathbf1_{A'})]>0.
$$

The integrand is nonnegative and is positive on an open set with $t/w_b<u<t/w_a$ and all other coordinates near zero. In (2), all coordinates of minimum weight therefore attain $M(c)$. Taking $\eta_i=(c-\lambda_i)_+$ gives $B_\eta=B(c)$, and at $\tau=M(c)$ all positive multipliers correspond to saturated blocks.

For the ball $B_{\rm sph}=\{X\le q\}$, the identity $r f_d(r)=d f_{d+2}(r)$ for the chi-square density $f_d$ gives

$$
E_{B_{\rm sph}}X/d=C_{d+2}(q)/p=m_p.
$$

Every variance on the ball equals $m_p$. For any set of probability $p$, the quantile comparison in the first term of (3), applied to $X$, gives $E_A X\ge d m_p$, with equality only for the ball. For symmetric sets $V(A)\ge E_A X/d$, giving the feasibility threshold. Under anisotropy the largest variance on the Euclidean ball strictly exceeds the average variance, so $v_E>m_p$.

The smallest and largest componentwise ratios of two weight vectors also bound the ratio of their quantiles, proving continuity of $t(c)$. Indicators converge off the null boundary, and the $R_i$ are integrable, so dominated convergence gives continuity of $M$. The intermediate value theorem yields an interior solution, and (3) proves its optimality. For $\tau\ge v_E$ take $\eta=0$.

If two values of $c$ give the same $M$, both sets are optimal at that cap and hence agree almost surely. Distinct axial radii would put an open neighborhood of an intermediate point in their symmetric difference. The squared ratio of longest to shortest radius is $\lambda_k/c$, which identifies $c$. For $k\ge2$, continuity, injectivity and the endpoint ordering imply strict decrease. For $k=1$ the interval is a singleton.

### 3.3 Extension to all measurable sets

For a fixed vector $a$ and positive diagonal matrix $W$, write $\widetilde Q_a=(\xi-a)^\top W(\xi-a)$ and $F_a(s)=P(\widetilde Q_a\le s)$. Under the unconditional law,

$$
F_a(s)\le F_0(s),\qquad F_a(s)<F_0(s)\quad(a\ne0,\ 0<s<\infty). \tag{4}
$$

To see this, remove the shifts one coordinate at a time. Fix the other coordinates. If the section is an interval of radius $r>0$ whose center has absolute value $b$, recentering increases its standard normal probability by

$$
\int_0^b\{\varphi(u-r)-\varphi(u+r)\}\,du,
$$

where $\varphi$ is the standard normal density. For $b>0$ the increase is strict because $|u-r|<u+r$ for $u>0$. Empty or singleton sections contribute zero. At $s>0$, the other coordinates fall near their centers with positive probability, giving a positive radius. In one dimension the radius is always positive. Integration using independence proves (4).

Let $F_0(t)=p$ and $B=\{\widetilde Q_0\le t\}$. For any $P(A)=p$, expanding positive parts and integrating gives

$$
\begin{aligned}
p(E_A \widetilde Q_a-E_B \widetilde Q_0)
&= E[(t-\widetilde Q_a)_+\mathbf1_{A^c}]+E[(\widetilde Q_a-t)_+\mathbf1_A]\\
&\quad+\int_0^t\{F_0(s)-F_a(s)\}\,ds\ \ge 0. \tag{5}
\end{aligned}
$$

The integral uses $E[(t-\widetilde Q_a)_+]=\int_0^t F_a(s)\,ds$. The translated set $\{\widetilde Q_a\le t\}$ need not have probability $p$. For $a\ne0$ the integral is strictly positive. For $a=0$ the null boundary implies equality only when $A=B$ almost surely.

Now fix $A$ and take $a=E_A\xi$. With $W=I_d$, (5) yields $dV(A)\ge\operatorname{tr}K_A\ge d m_p$. Feasibility at the lower endpoint forces agreement with the ball. Next take $W=W_\eta$ and put $H_A=\|\mu_A\|^2=a^\top\Lambda a$. Then

$$
L(A)-H_A-b(\eta)=
\{\operatorname{tr}(W_\eta K_A)-E_{B_\eta}Q_\eta\}
+\operatorname{tr}\{U_\eta(\tau I_d-K_A)\}. \tag{6}
$$

The first term is nonnegative by (5). For feasible sets the second is the trace of the positive semidefinite matrix $U_\eta^{1/2}(\tau I_d-K_A)U_\eta^{1/2}$. For every measurable set $A$ satisfying $P(A)=p$ and $V(A)\le\tau$, the multipliers $\eta_*$ and candidate from Section 3.2 therefore give

$$
L(A)\ge L(B_*)+H_A,\qquad L(B_*)=b(\eta_*)=\max_{\eta\ge0} b(\eta). \tag{7}
$$

If $L(A)=L(B_*)$, then $H_A=0$, so positive definiteness forces $a=0$. Equality in (5) then identifies the set. The weak comparison in (4) suffices for uniqueness under the original loss. This proves Theorem 1.

**Corollary 1 (Centered loss).** Minimizing $\operatorname{tr}K_D=L(A)-H_A$ under the same constraints gives the same value and optimizer. Equation (6) gives the value. Since the mean term has already been removed, we use the strict comparison in (4) through (5) to rule out nonzero $a$. Since the boundary has probability zero, equality in the inequality in (7) also holds only when the acceptance set agrees with $B_*$ almost surely.

## 4. Equivalence with other rules and scope

### 4.1 Matching acceptance probabilities

Calibrate every threshold to the same $p$. Two ellipsoids in the same eigenbasis agree up to null sets exactly when their positive weights in whitened coordinates are proportional. The axial argument in Section 3.2 identifies each weight divided by its threshold. The converse follows from uniqueness of the quantile.

**Proposition 2 (Equivalence of rules).** Suppose $k\ge2$ and write $a=\lambda_1$, $h_*=\lambda_k$. For the ridge criterion $D^\top(\Sigma+\rho I)^{-1}D$ and the weighted sum $Y+bX$, take $\rho,b\ge0$. Their weights after whitening are $\lambda_i/(\lambda_i+\rho)$ and $\lambda_i+b$, respectively.

- For $a<c<h_*$ either family can match the optimum exactly if and only if $k=2$. The necessary and sufficient parameters in that case are

$$
\rho=\frac{a(h_*-c)}{c-a},\qquad b=\frac{h_*(c-a)}{h_*-c}. \tag{8}
$$

- At $c=a$, the weighted sum with $b=0$ and the normalized ridge limit $\rho\to\infty$ match the optimum. At $c=h_*$ the matches are ridge with $\rho=0$ and the normalized weighted-sum limit $b\to\infty$. Neither limiting match occurs at a finite parameter in its own family.
- The two-threshold rule $\{X\le x,\ Y\le y\}$ with $x,y>0$ matches exactly when $c=a$ and $y/x\le a$, or $c=h_*$ and $y/x\ge h_*$.

Matching the extreme weight ratio to $c/h_*$ yields (8) and the endpoint conditions. For an interior solution with $k\ge3$ and $c\ge\lambda_2$, the first two optimal weights coincide, whereas both rules in (8) have strictly increasing weights. For $c<\lambda_2$, the top two optimal weights divided by their eigenvalues both equal one, whereas those ratios strictly decrease for both rules.

For two thresholds the endpoint cases follow from $aX\le Y\le h_*X$. If $a<y/x<h_*$, the inverse squared radius in a unit direction $e$ is $\max(1/x,e^\top\Lambda e/y)$, with each term dominant on a different open patch. Almost sure agreement with an ellipsoid would imply agreement of the continuous radii everywhere. By homogeneity, equality on the first patch extends to an open cone. Polynomial identity then forces the matrix to be $I_d/x$ everywhere, contradicting the second patch. For $k=1$ all the rules select the same ball.

For a fixed feasible symmetric set differing from the optimum on a set of positive probability, the first term of (3) gives a positive loss gap. With the spectrum, $p$ and an interior $\tau$ fixed, the minimum gap is also positive for the two-threshold family and, if $k\ge3$, for each of the ridge and weighted-sum families. Represent the first family by $y/x\in[a,h_*]$ and include the limits of the others via $s=u/(1+u)$ for $u=\rho,b$. Weights normalized by their maximum remain positive and continuous. For two thresholds use the quantile of $\max(X,Y/z)$ at $z=y/x$. The ratio bounds and dominated convergence of Section 3.2 again give continuous $L,V$. Each feasible parameter set is compact and contains the ball, so noncoincidence persists at its minimum. As $\tau\downarrow m_p$ the gap tends to zero by comparison with the ball.

Calibration in (2) uses the quantile and truncated moments of one quadratic form. Comparing two-threshold rules involves following a contour of constant joint probability. The computational section compares the holonomic gradient method (HGM) and direct integration for the latter task.

### 4.2 A finite-population counterexample

Take four units with covariates $W=s(3,-2,-1,0)$, $s=\sqrt{3/14}$, and uniformly assign two to treatment. The sample variance is one and $D/s$ is uniform on $-3,-2,-1,1,2,3$. At $p=1/3$ and $\tau=1/18$, every symmetric pair is infeasible since its variance is at least $3/14$.

For selected values $u,v$, the formulas $V=3(u-v)^2/56$ and $L=3(u^2+v^2)/28$ show that precisely the four pairs differing by one are feasible. The pairs $\{1,2\}$ and $\{-2,-1\}$ tie at $L=15/28$, while all four tie at centered loss $3/56$. Even with both potential outcomes equal to $W$, the expected difference in means under $\{1,2\}$ is $3s/2$. Finite assignments need not yield a symmetric or unique optimum, and equal group sizes alone do not ensure unbiasedness.

## 5. Calibration and loss comparisons under the Gaussian model

In the six-dimensional example, even after optimization over each full parameter range, the excess losses relative to the optimal ellipsoid were 4.19% for two thresholds, 4.32% for the weighted sum and 18.88% for ridge. When we varied the spectrum and the variance cap, the ordering of the medians for ridge and two thresholds depended on which inputs entered the comparison. We distinguish certified minima in the reference example from numerical candidates across inputs.

### 5.1 Calibration at a fixed acceptance probability

Let $n=(n_i)$ collect the degrees of freedom of the independent $R_i$. For a single ellipsoid write $F_n(t;w)=P(\sum_i w_i R_i\le t)$ and solve $F_n(t;w)=p$ anew for every weight vector. With $e_i$ the $i$th unit vector, the identity $r f_{n_i}(r)=n_i f_{n_i+2}(r)$ gives

$$
v_i=\frac{F_{n+2e_i}(t;w)}{p},\qquad V=\max_i v_i,\qquad
L=\sum_i n_i\lambda_i v_i .
$$

The original eigenvalues enter the loss for every choice of acceptance weights. In double precision we expanded each $w_i R_i$ as a mixture of gamma variables with common scale $2\min_i w_i$ and convolved the coefficients to evaluate the distribution function. We checked the endpoints using Theorem 1 and solved $M(c)=\tau$ in (2) by bisection when $m_p<\tau<v_E$.

Rounding at the boundary can change the sign of the constraint residual. We increased $c$ toward the ball and took the first interior candidate in at most 24 trials meeting both $V\le\tau-10^{-8}$ and a loss increase budget of $10^{-7}$. For numerical checks we used the estimated boundary loss as the reference. Where interval checks were available, we used the upper endpoint for $V$ and bounded the increase by subtracting a lower bound on the dual value in (7) from an upper bound on loss. The margin is unattainable at the endpoint where only the ball is feasible.

For two thresholds let $F(x,y)=P(X\le x,Y\le y)$ and solve $F(x,zx)=p$ for $z=y/x\in[\lambda_1,\lambda_k]$. For $k\ge2$ in the interior,

$$
x'(z)=-\frac{x F_y}{F_x+zF_y}<0,\qquad y'(z)=\frac{x F_x}{F_x+zF_y}>0 .
$$

As $z$ increases, the incoming and departing masses are equal, with $Y$ above the old cap for the former and at or below it for the latter. Thus $L$ increases strictly and the smallest feasible ratio minimizes loss. Coordinate exchange preserves $X$, so the argument of Section 3.2 gives $V=v_1$. For two blocks of any dimensions or three blocks of dimension two each, $V$ decreases strictly. Indeed, given $s=Y/X$, the mean of $R_1/X$ decreases linearly for two blocks. For three blocks of dimension two the vector of proportions is uniform on a triangle, so the midpoint of its cross section gives

$$
E[R_1/X\mid s]=\frac12\left(\frac{\lambda_3-s}{\lambda_3-\lambda_1}
+\frac{(\lambda_2-s)_+}{\lambda_2-\lambda_1}\right).
$$

On the departing face $X=x$ we have $s<z$. On the incoming face $Y=y$ we have $s>z$ and $X=y/s<x$. Independence of radius and direction therefore gives a larger mean $R_1$ on the departing face in an infinitesimal exchange. We used bisection where this monotonicity holds. Otherwise we paired the two threshold minima and the two maxima on each $z$ interval. The nested rectangles bound $E[R_1\mathbf1_A]$, which we divide by $n_1p$ to bound $V$. We subdivided unresolved intervals from the left.

### 5.2 Six-dimensional reference example

We set $\lambda=(0.1,0.5,2.4)$, $n=(2,2,2)$, $p=0.01$ and $\tau=0.18$. The Euclidean ball gave $L\approx0.344867$ with $V\approx0.436729$ above the cap. The boundary solution for the ellipsoid gave $c\approx0.482442195$ and $t\approx0.747502036$. We left feasibility undecided for both double-precision boundary solutions, the ellipsoid and the two-threshold rule, since $|V-\tau|<10^{-12}$.

Let $L_0$ be the loss after increasing the 50-digit boundary estimate of $c$ by $10^{-20}$, and $L^*$ the minimum in (1). Interval evaluation of the distribution of sums of exponentials enclosed the quantile and moments, giving $L^*\approx0.406955931842199$ and $0\le L_0-L^*<1.70\times10^{-21}$. The separate candidate with the margin in Section 5.1 gave $L-L^*<1.31\times10^{-8}$. The guarantees below use the stored decimal coefficient or ratio and the exact $p$ quantile. Rounding the threshold to the displayed digits need not preserve the exact probability.

For the weighted sum and ridge we used $b=u/(1-u)$ and $\rho=(1-u)/u$, respectively, with $0\le u\le1$ including limits. We first evaluated 65 points $u=j/64$, refined each transition to $V\le\tau-10^{-9}$ by 32 bisections and fixed the lowest-loss candidate passing the test. For two thresholds we used the right endpoint $z=0.57705602123$ of the interval given below.

**Table 5.1. Feasible fixed candidates. Excess is $100(L/L_0-1)$.**

| Rule | $L$ | Excess (%) |
|---|---:|---:|
| Ellipsoid (50-digit interior solution) | 0.406955932 | 0.00 |
| Two thresholds | 0.423990376 | 4.19 |
| Weighted sum | 0.424530324 | 4.32 |
| Ridge | 0.483774809 | 18.88 |
| Mahalanobis | 0.639288725 | 57.09 |

![Loss against maximum variance ratio by rule](../../experiments/comparison/curves.svg)

**Figure 5.1. Loss against maximum variance ratio in the reference example.** Shading marks $V\le0.18$. Lines connect 65 points per rule and circles mark the candidates in Table 5.1. Floor denotes the ellipsoid with a weight floor and Joint denotes two thresholds. We used no interpolation of these curves to decide feasibility or optimality.

**Table 5.2. Certified enclosures of the feasible minimum $L_f$ over each full parameter range. Excess is $100(L_f/L^*-1)$.**

| Family | $L_f$ | Excess (%) |
|---|---:|---:|
| Two thresholds | (0.42399037622625, 0.42399037623246) | 4.19 |
| Weighted sum | [0.42453032273250, 0.42453032273274] | 4.32 |
| Ridge | [0.48377480789944, 0.48377480789995] | 18.88 |

For two thresholds, integrating polynomial bounds on the exponential density over tetrahedra gave $0.57705602121<z_*<0.57705602123$. The right endpoint is feasible and lies slightly above the minimizing ratio.

For the weighted sum and ridge, the three blocks of dimension two allow a check over the full range. Write $t$ for the quantile of $S=\sum_i w_i(u)R_i$ and $f_S$ for its density. For fixed linear $H(R)$, eliminating $t'$ by differentiating the constant probability gives

$$
\frac{d}{du}E[H\mid S\le t]=-\frac{f_S(t)}p
\operatorname{Cov}\left(H,\sum_i w_i'R_i\mid S=t\right).
$$

On $S=t$, increasing one $w_iR_i$ lowers the upper truncation point of the exponential tilt governing another component. Thus distinct components have negative covariance, and the fixed sum gives zero row sums for the covariance matrix. For weights $(1-u)\lambda_i+u$ and $\lambda_i/(1-u+u\lambda_i)$ in eigenvalue order, $w_i'/w_i$ decreases and $\lambda_i/w_i$ increases for $u>0$. The covariance above is therefore positive for $H=R_1/2$ and negative for $H=Y$ when $u>0$. Since $V$ decreases and $L$ increases, it suffices to bracket the first feasible point using rational arithmetic.

Loss fell from the fixed candidates by only about $1.196\times10^{-9}$ for the weighted sum and $1.412\times10^{-9}$ for ridge. The percentages thus agree across the two tables to two decimal places. With the same $p,\tau$ and $\lambda=(0.1,2.4)$, $n=(2,2)$, equation (8) gives exactly zero minimum excess for both families.

### 5.3 Variation with the spectrum and variance cap

We normalized the mean eigenvalue counting multiplicities to one for eight combinations of eigenvalue ratios and multiplicities (dimensions 4, 6 and 12). We crossed each shape with $p\in\{0.01,0.05\}$ and five caps, using the corresponding $m=m_p$ and $e=v_E$.

$$
\tau\in\{0.9m,\ m,\ m+0.25(e-m),\ m+0.75(e-m),\ e+0.1(1-e)\}.
$$

The original 80 inputs comprised 16 infeasible cases, 16 at equality where only the ball is feasible, 32 interior cases and 16 with an inactive constraint. We counted candidates passing either interval or numerical checks. We required an absolute probability residual at most $10^{-12}$ and withheld decisions when $|V-\tau|\le10^{-12}$. Thus the theoretically feasible ball at equality did not count as a pass. Only the 16 inactive cases passed for all six rules.

**Table 5.3. Counts passing by rule. The follow-up covered only interior inputs.**

| Rule | Original 80 | Original 32 interior | Same 32 after follow-up |
|---|---:|---:|---:|
| Ellipsoid | 40 | 24 | 32 |
| Mahalanobis | 48 | 32 | 32 |
| Ridge | 48 | 32 | 32 |
| Weighted sum | 48 | 32 | 32 |
| Two thresholds | 32 | 16 | 16 |
| Euclidean | 16 | 0 | 0 |

For interior inputs we used the grid search of Section 5.2 for the weighted sum and ridge and also used $\tau-10^{-9}$ as the search cap for two thresholds. In the eight pending ellipsoid cases, a separate angular quadrature (40 and 64 nodes per axis) agreed with the series at both the boundary and the interior candidate. This raised the count shared by the first four rules in Table 5.3 from 24 to 32. The ellipsoid had interval guarantees in 12 cases and numerical checks in 20.

Adding two thresholds left 16 inputs in the primary five-rule comparison. In each of the other 16, subdivision left unresolved intervals to the left of the candidate, each at most $10^{-11}$ wide. Integer arithmetic verified $V'(z)<0$ over the remaining region for the stored inputs treated as binary rationals. Endpoint signs and exclusion of earlier intervals relied on double precision, leaving global optimality at the original $\tau$ uncertified. Only the sensitivity analysis included these 16 additional candidates satisfying $|F-p|\le10^{-12}$ and $V-\tau<-10^{-12}$.

**Table 5.4. Median excess loss (%) for interior inputs. We computed $100(L/\widehat L_*-1)$ using the estimated ellipsoid boundary loss $\widehat L_*$ for each input before taking medians.**

| Rule | Four rules, 32 | Five rules, 16 | Sensitivity, added 16 | Sensitivity, all 32 |
|---|---:|---:|---:|---:|
| Ellipsoid (interior) | 0.0000011 | 0.0000010 | 0.0000011 | 0.0000011 |
| Mahalanobis | 33.708 | 34.041 | 33.708 | 33.708 |
| Ridge | 1.198 | 0.224 | 2.546 | 1.198 |
| Weighted sum | 0.101 | 0.034 | 0.194 | 0.101 |
| Two thresholds | — | 1.084 | 0.745 | 0.939 |

We took the upper end of the reference range to be the certified upper bound on interior loss when available, and otherwise the larger of the boundary and interior estimates. For both ridge and the weighted sum, loss exceeded the upper end of the ellipsoid reference range plus an empirical allowance of $10^{-9}\max(1,L)$ in 24/32 cases. The other eight comprised four two-block inputs and four three-block inputs with the two smallest eigenvalues in the ratio $1:1.0000000001$. Failure to resolve a difference in the latter group does not establish exact equivalence.

For example, with two dimensions per block, $p=0.01$ and the lower interior cap, ridge excess was 13.14% and 0.34% for ratios $(1,4,16)$ and $(1,13,16)$ despite equal condition numbers. At the higher interior cap it fell to 1.53% for the first shape. Absolute caps also vary across shapes. The reversal of the ridge and two-threshold medians in Table 5.4 reflects the change of inputs. These medians do not rank rules on each input or rank the within-family minima.

### 5.4 Calibration time and contour tracing

In the reference example, medians over five runs after one warm-up were 5.01 ms for the ellipsoid boundary search and 14.39 ms in total including the move and checks for the margin in Section 5.1. The numerical two-threshold search took 8.02 ms, and grid searches took 10.43 ms for the weighted sum and 10.33 ms for ridge. These calibration times exclude construction of the high-precision reference in Table 5.1 and the certificates in Table 5.2.

Separately, we timed dense evaluation of the two-threshold contour in the same example. We augmented 1,025 logarithmically spaced points on $[0.1,2.4]$ with five points at or near eigenvalues. The holonomic gradient method (HGM) [7] integrates differential equations for the thresholds and moments between eigenvalues, solves directly near knots and restarts on the next interval. Since transport keeps $F$ constant by construction, we reevaluated the probability at the returned thresholds and solved directly at points failing the checks. Both the single-ellipsoid calibration and the numerical two-threshold search above ran without HGM.

**Table 5.5. Contour on 1,030 ascending points. Runtime is the median of five runs including initialization and internal checks. Total adds one independent check of all points to the median run.**

| Method | Root solves | Runtime (ms) | Total (ms) |
|---|---:|---:|---:|
| Direct solve | 1029 | 105.11 | 362.70 |
| Previous root as start | 1029 | 82.11 | 328.53 |
| Reused quadrature nodes | 1029 | 70.08 | 318.22 |
| Piecewise interpolation | 55 | 67.85 | 324.22 |
| HGM | 8 | 84.90 | 361.40 |

Absolute tolerances against independent conditional integration were $10^{-10}$ for $F$ and $10^{-8}$ for $x,y,v_i,L,V$. Every method passed at all points in Table 5.5. On a separate descending grid of nine points starting near a boundary, four HGM points exceeded tolerance. All passed after switching those points to direct solves. Integration and checks still cost time when fewer roots are needed. Timings depend on the implementation and grid, and the single runs per input across spectra also cannot establish a general speed ranking.

## 6. Calibration and treatment effect estimation in a finite population

How often does an ellipsoid calibrated under the Gaussian model meet both targets when group sizes are fixed? Does a rule with lower average imbalance also yield more precise treatment effect estimates in every direction? We examined the first question in 30 calibration repetitions and the second in a separate estimation experiment with five repetitions per allocation ratio. The calibration procedures differed, so we report the experiments separately.

### 6.1 Fixed covariates and evaluation

We used six pretreatment covariates for the 445 individuals in jtrain2 [8]. These were age, years of education (educ), marital status (married), lack of a high school diploma (nodegree), and earnings in 1974 and 1975 (re74 and re75). We centered each column across individuals and divided by its sample standard deviation with denominator $N-1$ to obtain $W_i$. We selected 185 individuals uniformly for treatment and assigned the remaining 260 to control. The estimation experiment also used equal groups of 222 after restandardizing the first 444 observations. This comparison changes both the allocation ratio and the population, since we dropped the last observation. In Sections 6.1–6.5 we did not use the original treatment assignments or outcomes. The estimand was the finite-population average treatment effect under synthetic potential outcomes.

Let $h^2=1/N_T+1/N_C$ and $D=(\bar W_T-\bar W_C)/h$. Write $\lambda_j$ for the eigenvalues of the sample covariance $\Sigma$ of the $W_i$ in increasing order, $e_j$ for the corresponding unit eigenvectors, and $\xi_j=e_j^\top D/\sqrt{\lambda_j}$. Each stream contained 200,000 assignments. We recorded the fraction accepted, $F$, and computed the following quantities on the accepted assignments.

$$
X=\|\xi\|^2,\quad Y=\|D\|^2,\qquad
L=E_A Y,\qquad V=\lambda_{\max}(\operatorname{Cov}_A(\xi)).
$$

Here $E_A$ denotes the empirical mean after acceptance. We centered the covariance at the accepted mean and divided by the number accepted. The loss $L$ includes the squared norm of the mean. With targets $p=0.01$ and $\tau=0.18$, a rule passed the point check if $0.009\le F\le0.011$ and $V\le0.18$ on evaluation.

For each allocation ratio and repetition we generated independent calibration and evaluation streams. All rules shared each stream and remained fixed after calibration. Whenever we calibrated a threshold, we used the 2,000th smallest calibration score and included all ties. The unchanged Gaussian design used its original weights and threshold. Averages give equal weight to every repetition, including failures, except where we explicitly restrict to repetitions in which both rules passed.

### 6.2 Calibration margins and performance on evaluation

We repeated calibration 30 times with 185 treated and 260 controls. Within each family we calibrated thresholds for 42 candidates and minimized calibration $L$ among those satisfying $V\le(1-\delta)\tau$ on calibration, breaking ties in favor of the smaller coefficient. The margins $\delta$ were 0%, 5%, and 10%. The evaluation cap was the same throughout.

- The ellipsoid with a weight floor used the score $\sum_{j=1}^6\max(\lambda_j,c)\xi_j^2$. We took 41 equally spaced values of $c$ on $[\lambda_1,\lambda_6]$ and the numerical Gaussian solution.
- The two-threshold score was $\max(X,Y/z)$ and the weighted sum was $(1-u)Y+uX$. We used 42 equally spaced values of the ratio $z$ on the same eigenvalue interval and 42 of $u$ on $[0,1]$. All grids included both endpoints.

The two controls used the Gaussian ellipsoid unchanged or recalibrated only its threshold at the same $c$. We treated the Gaussian solution as a numerical candidate subject to rounding at the constraint boundary.

Each repetition used two independent evaluation streams. Only the primary stream determined whether a rule passed. The interval check required the entire two-sided 97.5% Clopper–Pearson interval for $F$ to lie within the acceptance band and a one-sided 97.5% upper bound for $V$ to be at most $\tau$. We resampled the accepted rows with replacement at the original accepted sample size, recentered each sample, and used the 97.5th percentile of 1,000 bootstrap values of $V$. This gives an approximate 95% joint check for a fixed rule. Coverage can fail, for example, with a repeated largest eigenvalue. We made no multiplicity adjustment across rules or repetitions.

**Table 6.1. Primary evaluation means and counts meeting both targets in 30 repetitions per row**

| Rule | Margin | F (%) | V | L | Point | Interval |
|---|---:|---:|---:|---:|---:|---:|
| Gaussian design | — | 0.9554 | 0.18518 | 0.54206 | 2 | 0 |
| Threshold only | — | 1.0040 | 0.18814 | 0.55207 | 1 | 0 |
| Ellipsoid | 0% | 1.0059 | 0.17638 | 0.55806 | 22 | 1 |
| Ellipsoid | 5% | 1.0067 | 0.16899 | 0.56216 | 30 | 14 |
| Ellipsoid | 10% | 1.0044 | 0.15944 | 0.56797 | 30 | 25 |
| Two thresholds | 0% | 1.0029 | 0.17426 | 0.56378 | 23 | 5 |
| Two thresholds | 5% | 1.0032 | 0.16595 | 0.56923 | 30 | 19 |
| Two thresholds | 10% | 1.0058 | 0.15885 | 0.57508 | 30 | 25 |
| Weighted sum | 0% | 1.0039 | 0.17701 | 0.56025 | 18 | 4 |
| Weighted sum | 5% | 1.0031 | 0.16857 | 0.56524 | 30 | 15 |
| Weighted sum | 10% | 1.0041 | 0.15903 | 0.57259 | 30 | 26 |

Every condition yielded measurements in all 30 repetitions. Recalibrating only the threshold brought mean acceptance closer to target, but mean $V$ exceeded the cap. In all three families, larger margins reduced mean $V$ and raised mean $L$. For the ellipsoid with a 10% margin, the upper bound for $V$ met the cap every time. All five interval failures arose from the interval for $F$ extending outside the band. Counts on this population and these grids do not establish future success probabilities or justify recommending a margin.

Let $a,b$ denote the primary and secondary estimates of $V$ for the same fitted rule $\mathcal R$. They are conditionally independent and identically distributed. We estimated the mean evaluation variance for fixed rules, $E[\operatorname{Var}(a\mid\mathcal R)]$, by averaging $(a-b)^2/2$ across repetitions. We estimated the variation due to recalibration, $\operatorname{Var}(E[a\mid\mathcal R])$, by the sample covariance of $a,b$. For the ellipsoid with a 5% margin the estimates were $8.03\times10^{-6}$ and $1.07\times10^{-5}$, respectively. The second component concerns the conditional expectation of an estimate based on 200,000 assignments. Bias in estimating the largest eigenvalue remains. With finitely many repetitions the sample covariance can even be negative.

**Checking the variance cap alone.** We ran 64 new calibrations with groups of 185 and 260, 42 candidates per family and a 5% margin. On primary evaluation the one-sided 97.5% bootstrap upper bound for $V$ was at most 0.18 in 45, 48 and 37 repetitions for the ellipsoid, two thresholds and weighted sum, respectively. Requiring the interval for $F$ also to lie within tolerance reduced these counts to 39, 43 and 30. All denominators were 64.

Differences in cap-only pass rates (ellipsoid minus comparator, in percentage points) were −4.69 [−23.12, 14.55] against two thresholds and +12.50 [−9.62, 32.58] against the weighted sum. For each pair we subtracted opposite endpoints of exact binomial intervals for the two probabilities of discordance. Using 98.75% for each of four intervals gives at least 95% simultaneous coverage. Both difference intervals included zero and extended outside ±10 points, leaving both superiority and equivalence within that margin undecided. Evaluating the same rules on a separate stream gave the same decision and did not increase the repetition count. Passing does not guarantee the true variance cap.

### 6.3 Average and direction-specific estimation error

We used a separate set of five repetitions for each allocation ratio. For 185 treated and 260 controls we reused the pilot calibration and evaluation streams. The refitted ellipsoid used a 5% margin to select weights and threshold. For the two-threshold rule we calibrated only the cutoff of $\max(X/1.134419243394843,Y/0.8004887008161871)$, keeping the ratio fixed for both allocations. Mahalanobis and Euclidean rules used $X$ and $Y$, respectively. The two-threshold and ellipsoid rules thus differed in the scope of the coefficient search.

We set $Y_i(0)=W_i^\top\beta_0+u_i$ and $Y_i(1)=1+W_i^\top\beta_1+u_i$. Centering gives an average treatment effect of one. First let $\beta_0=\beta_1=\beta$ and $u_i=0$. The unadjusted difference in means has error $h\beta^\top D$. Averaging uniformly over the unit sphere before whitening gives

$$
E_\beta[\operatorname{MSE}_A]=h^2L/6,\qquad
E_\beta[\operatorname{Bias}_A^2]=h^2\|E_A D\|^2/6 .
$$

The 12 directions $\pm e_j$ reproduce the first two spherical moments exactly. Direction-averaged MSE therefore rescales $L$ on the same accepted rows and provides no independent evidence. Under the normalization $\beta^\top\Sigma\beta=1$, the maximum variance is $h^2V$. When the accepted mean is nonzero, calculating maximum MSE requires the uncentered second moment.

**Table 6.2. Means over all five repetitions and counts passing the point check. MSE is averaged over directions for the unadjusted estimator**

| Treated/control | Rule | F (%) | V | L | MSE × 10⁶ | Passed |
|---|---|---:|---:|---:|---:|---:|
| 185/260 | Complete randomization | 100.0000 | 1.0077 | 6.0015 | 9253.9 | — |
| 185/260 | Gaussian design | 0.9460 | 0.1822 | 0.5432 | 837.6 | 1/5 |
| 185/260 | Threshold only | 0.9835 | 0.1855 | 0.5509 | 849.5 | 0/5 |
| 185/260 | Refitted ellipsoid | 0.9823 | 0.1642 | 0.5614 | 865.7 | 5/5 |
| 185/260 | Two thresholds | 0.9844 | 0.1755 | 0.5607 | 864.5 | 5/5 |
| 185/260 | Mahalanobis | 1.0062 | 0.1169 | 0.6535 | 1007.6 | 5/5 |
| 185/260 | Euclidean | 0.9877 | 0.2601 | 0.5414 | 834.7 | 0/5 |
| 222/222 | Complete randomization | 100.0000 | 1.0083 | 6.0023 | 9012.5 | — |
| 222/222 | Gaussian design | 0.9606 | 0.1825 | 0.5446 | 817.7 | 0/5 |
| 222/222 | Threshold only | 1.0202 | 0.1866 | 0.5570 | 836.3 | 0/5 |
| 222/222 | Refitted ellipsoid | 1.0178 | 0.1679 | 0.5652 | 848.7 | 5/5 |
| 222/222 | Two thresholds | 1.0276 | 0.1770 | 0.5675 | 852.1 | 4/5 |
| 222/222 | Mahalanobis | 1.0144 | 0.1157 | 0.6517 | 978.6 | 5/5 |
| 222/222 | Euclidean | 1.0233 | 0.2545 | 0.5482 | 823.1 | 0/5 |

Complete randomization served as an unconstrained control. For both allocation ratios the Euclidean rule had lower direction-averaged MSE than the refitted ellipsoid and never passed the point check. Ranking rules by loss alone therefore misses the constraint.

**Table 6.3. Paired differences in unadjusted MSE (refitted ellipsoid minus two-threshold rule). Mean differences and two-sided 95% $t$ intervals, all multiplied by $10^6$**

| Treated/control | Subset | Pairs | Direction average | Third component (increasing eigenvalue order) |
|---|---|---:|---:|---:|
| 185/260 | All (both passed in every pair) | 5 | +1.16 [−7.09, 9.42] | +65.49 [34.10, 96.88] |
| 222/222 | All | 5 | −3.44 [−11.28, 4.41] | +61.80 [37.02, 86.58] |
| 222/222 | Both passed | 4 | −3.31 [−14.91, 8.29] | +60.17 [24.12, 96.22] |

We paired repetitions sharing calibration and evaluation streams. The accepted assignments could differ between rules. The subset in which both passed uses the point check. For each interval we used the sample standard deviation of the paired differences divided by the square root of the number of pairs, with one fewer degree of freedom than pairs. With equal groups, the ellipsoid had lower direction-averaged MSE and higher MSE along the third principal component both overall and in this subset. In the four pairs where both rules passed, mean differences in $L,V$ were $-0.00220,-0.00647$, respectively, and every third-component MSE difference was positive. All intervals for direction-averaged differences included zero, which does not establish equivalence. These exploratory intervals rely on few repetitions and omit adjustments for selection on passing or comparison across directions.

### 6.4 Residuals and regression adjustment

Let $U$ denote the difference in group means of the residuals and $\beta_*=(N_C\beta_1+N_T\beta_0)/N$. The error of the difference in means is $h\beta_*^\top D+U$. Its MSE includes $E_A U^2$ and the cross term $2h\beta_*^\top E_A[DU]$. As a benchmark with known slopes, fixed adjustment subtracts $\beta_0^\top\Delta W/2$ from the difference in means. For ordinary least squares (OLS) we used the treatment coefficient from a regression on an intercept, the treatment indicator and all six covariate main effects, fitted separately for each assignment. The fixed-slope formula does not apply to this estimator.

The weak association model used common slope $0.1e_6$ and a fixed vector of standardized normal draws as residuals. The nonlinear model used common slope $0.4e_6$ and residuals obtained by standardizing $\mathrm{age}^2+\mathrm{re74}\times\mathrm{re75}$ computed from the standardized columns. The heterogeneous effect model used $\beta_0=e_1,\ \beta_1=e_6$ and zero residuals.

**Table 6.4. Refitted ellipsoid with 185 treated and 260 controls. Means over all five repetitions, multiplied by $10^6$**

| Model | Unadjusted MSE | Fixed MSE | OLS MSE | OLS squared bias | OLS variance |
|---|---:|---:|---:|---:|---:|
| Third component, no residuals | 991.37 | 247.84 | 0.00 | 0.00 | 0.00 |
| Weak association | 9298.46 | 9292.78 | 9324.74 | 4.29 | 9320.45 |
| Nonlinear | 4408.74 | 4461.69 | 4092.02 | 3.02 | 4089.00 |
| Heterogeneous effects | 440.33 | 370.62 | 59.83 | 3.66 | 56.17 |

OLS recovered the effect up to rounding in the common linear model without residuals. Its MSE exceeded unadjusted MSE under weak association and was lower under nonlinearity and heterogeneous effects. We squared the estimated bias within each repetition before averaging, so the squared bias estimates also include simulation error. The findings concern covariates from one dataset and fixed synthetic potential outcomes. They establish neither finite-population optimality of a rule nor a uniform benefit of adjustment.

### 6.5 Comparing 42 candidates per family

Do directional trade-offs persist when the two-threshold ratio fixed in Section 6.3 is also tuned? We held the rules selected in the 30 repetitions of Section 6.2 fixed and applied the common-slope, zero-residual outcomes of Section 6.3 to the same primary evaluation streams. We checked acceptance counts, acceptance rates and $L,V$ for all 270 combinations of repetitions, rules and margins. This reanalysis of Table 6.1 is separate from the five-repetition results.

**Table 6.5. Paired differences in unadjusted MSE (ellipsoid minus comparator) multiplied by $10^6$. Means include all 30 pairs, including failures. Directional averages include two-sided 95% $t$ intervals.**

| Margin | Comparator | Directional average | PC 3 | PC 6 |
|---|---|---:|---:|---:|
| 0% | Two thresholds | −8.81 [−10.76, −6.87] | +46.3 | −50.1 |
| 0% | Weighted sum | −3.36 [−4.80, −1.93] | +134.9 | −117.1 |
| 5% | Two thresholds | −10.90 [−12.73, −9.07] | +63.5 | −69.4 |
| 5% | Weighted sum | −4.74 [−6.49, −2.99] | +158.9 | −141.4 |
| 10% | Two thresholds | −10.97 [−12.98, −8.96] | +90.8 | −77.0 |
| 10% | Weighted sum | −7.14 [−9.19, −5.08] | +188.5 | −167.2 |

The directional average equals $h^2L/6$. All its difference intervals were negative and lay within 1% of the complete-randomization MSE for a unit-variance outcome with constant effect ($0.01h^2$, about 92.5 in table units). This benchmark is an absolute scale shared across directions. For illustration, the third and sixth principal components in increasing eigenvalue order showed mean differences against the weighted sum exceeding that benchmark in opposite directions at every margin. We made no adjustment for direction selection or multiplicity. At zero margin only one pair in each comparison passed both interval checks, so the all-pairs differences cannot be interpreted as differences conditional on joint success.

### 6.6 Supplement on observed earnings and missing potential outcomes

**Reassignment with zero effect.** For the 260 original controls we fixed both potential outcomes at each person's observed 1978 earnings (re78) and reassigned them in groups of 130. We restandardized covariates within this population and calibrated 42 candidates per family at a 5% margin. We took the square root of the MSE (RMSE) of the unadjusted difference in means within each repetition and averaged over all 30, including failures. Complete randomization averaged 680.20 dollars. Paired differences from complete randomization (rule minus complete randomization, dollars, 95% $t$ intervals) were +3.67 [−0.28, 7.63] for the ellipsoid, +4.75 [1.05, 8.44] for two thresholds and +2.98 [−0.83, 6.80] for the weighted sum. All six intervals, including those between rules, lay within the prespecified ±10 dollars.

**Original trial and imputations.** Mean earnings of the 185 treated individuals exceeded those of the 260 controls by 1,794.34 dollars. All 30 rules per family across the three families at the 5% margin in Section 6.2 rejected this assignment. Keeping observed outcomes fixed, we imputed the missing outcomes in 13 ways under constant effects or effects varying with 1975 earnings or education. Some scenarios truncated imputed earnings at zero. Taking each completed population's average effect as truth, we compared unadjusted MSE on the evaluation streams of Section 6.5. The point ranking of the ellipsoid and two thresholds reversed across imputations. All 26 paired 95% $t$ intervals across the 30 pairs per scenario for the ellipsoid minus two thresholds or the weighted sum included zero. Intervals in both experiments describe simulation variability conditional on fixed potential outcomes, without multiplicity adjustment.

## 7. Scope of verification and discussion

### 7.1 Proof and numerical verification

The proof for symmetric sets avoids inferring the full matrix constraint from block traces. We checked sufficiency on the candidate itself using sign changes and coordinate swaps. For asymmetric sets the comparison in (5) uses the unconditional distribution. We reviewed these arguments and cross-checked quantiles and moments in the reference example using rational integration over simplices and sections alongside calculations for sums of exponentials. Tables 5.1 and 5.2 share a reference value.

For a finite-dimensional centered Gaussian distribution with positive definite covariance and $0<p<1$, the Lean formalization covers Theorem 1 and Corollary 1, including whitening from the original coordinates. Over all measurable acceptance sets, it verifies the necessary and sufficient condition for feasibility, attainment of both minima and uniqueness up to Gaussian null sets. It also verifies the lower bound in (7) and its equality condition. The formal contour results assume regularity and sign conditions. The formal checks do not certify numerical integration errors or finite-population estimation accuracy.

### 7.2 Conclusion

In the centered Gaussian model with positive definite covariance, fixing the acceptance probability and the maximum variance ratio cap determines a unique minimum-loss rule over all measurable sets up to null sets whenever the problem is feasible. The whitened weights $\max(\lambda_i,c)$ bring the directions with large residual variance under Euclidean selection to a common cap. A sufficiently loose cap yields the Euclidean ball, and the feasibility threshold yields the Mahalanobis ball. With two distinct eigenvalues, ridge and the weighted sum can represent the same optimizer even in the interior.

With finitely many assignments, departures from Gaussian quantiles coexist with error from evaluating a calibrated rule in finitely many trials. The observed trade-off between margin and loss in one population gives no recommended margin for another. When a direction is known to predict the outcome, its error warrants evaluation alongside average loss. Small RMSE differences under zero effect leave the original trial unresolved. Only one potential outcome per person is observed, and the data do not recover the assignment and selection process for the recorded sample. Failure to detect differences under imputation establishes neither equivalence nor superiority in actual MSE.

## Reproducibility

The accompanying repository pins the numerical libraries and HGM implementation [7] in requirements.txt. We used pretreatment variables from jtrain2 [8], with seeds 903001–903030 for the 30 repetitions and 20261212–20261216 for the five repetitions. From the repository root, run the following to check the tables against saved values and recheck the formal proofs. The file paper/README.md documents input retrieval, random streams, recomputation and PDF generation. The 64 additional calibrations used seeds 904001–904064 and the 30 zero-effect repetitions used 104001–104030.

~~~sh
.venv/bin/python tools/check_paper.py
(cd lean && lake build && lake env lean Check.lean)
~~~

## References, software and data

[1] Morgan, K. L. and Rubin, D. B. (2012). [Rerandomization to improve covariate balance in experiments](https://arxiv.org/pdf/1207.5625v1#page=10). *Annals of Statistics* 40, 1263–1282.

[2] Branson, Z. and Shao, S. (2021). [Ridge rerandomization: An experimental design strategy in the presence of covariate collinearity](https://stephaneshao.github.io/pdf/RR_published.pdf#page=5). *Journal of Statistical Planning and Inference* 211, 287–314.

[3] Liu, Z., Han, T., Rubin, D. B. and Deng, K. (2023). [Bayesian criterion for Re-randomization](https://arxiv.org/pdf/2303.07904v2). arXiv:2303.07904v2.

[4] Schindl, K. and Branson, Z. (2026). [A Unified Framework for Rerandomization using Quadratic Forms](https://arxiv.org/pdf/2403.12815v3). arXiv:2403.12815v3.

[5] Cytrynbaum, M. (2026). [Finely Stratified Rerandomization Designs](https://arxiv.org/pdf/2407.03279v4#page=15). arXiv:2407.03279v4.

[6] Giné, E. and Nickl, R. (2021). [Mathematical Foundations of Infinite-Dimensional Statistical Models](https://www.statslab.cam.ac.uk/~rn289/Site/__files/FULLPDF.pdf#page=65). Revised edition, Cambridge University Press.

[7] [Holonomic Gradient Method for the Joint Distribution of Gaussian Quadratic Forms](https://github.com/satoof2/hgm-gaussian-quadratic-forms/tree/9cf405692e452a7d87e93057b4a89cb70006c1c6). Software and accompanying manuscript, revision 9cf4056.

[8] [jtrain2 data documentation](https://rdrr.io/cran/wooldridge/man/jtrain2.html). R package wooldridge. [CSV via Rdatasets](https://vincentarelbundock.github.io/Rdatasets/csv/wooldridge/jtrain2.csv).
