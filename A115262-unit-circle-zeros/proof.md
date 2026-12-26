# Proof of Peter Bala's unit-circle conjectures in OEIS A115262 and A003991

*24 December 2026. Proof on paper, with a computer check of small cases (`verify_unit_circle.py`). Not peer reviewed. Update, 26 December 2026: Conjecture 1 is now proved in Lean, by a shorter route; see `../lean/A115262.lean` and `A115262-proof.pdf`.*

OEIS = On-Line Encyclopedia of Integer Sequences.

## The three conjectures (Peter Bala, December 2026)

[A115262](https://oeis.org/A115262) ("Correlation triangle for n+1") has the row polynomials
$$R_n(y)=\sum_{k=0}^{n}T(n,k)\,y^k ,\qquad T(n,k)=\sum_{m=0}^{\min(k,\,n-k)}(k-m+1)(n-k-m+1).$$

- **Conjecture 1 (A115262).** For every $n\ge1$, all zeros of $R_n$ lie on the unit circle $|y|=1$.
- **Conjecture 2 (A115262).** For every $n\ge1$, all zeros of $R_n^{\#}(y)=\sum_{k=0}^{n} y^k/T(n,k)$ lie on $|y|=1$.
- **Conjecture 3 ([A003991](https://oeis.org/A003991), the multiplication table).** Row $n$ of the triangle is $X(n,m)=(n-m+1)\,m$ for $m=1,\dots,n$. Apart from $x=0$, all zeros of $\sum_{m=1}^{n}x^m/X(n,m)$ lie on $|x|=1$.

**All three are true, but only Conjecture 1 had no earlier proof that we could find.**

- **Conjecture 1** is proved in Section 1. The method is not new: devvv1337 used the same substitution, product of Chebyshev polynomials and Rolle argument for the sister entry A202674 on 12 Dec 2026 ([note](https://github.com/devvv1337/mathematical-results/blob/main/oeis/A202674/proof.pdf)).
- **Conjecture 2** is a direct corollary of W. Chen's 1995 theorem.
- **Conjecture 3 was already proved**: it follows from Y. Choo (Int. J. Math. Analysis 5 (2011), 1761-1766, Corollary 1), and benjanx-coder published a Lean proof on 21 Dec 2026 ([interlacing-roots](https://github.com/benjanx-coder/interlacing-roots)). It is included only because the same argument covers it.

```mermaid
flowchart TD
  A["Conjecture 1: zeros of R_n on |y| = 1"] --> B["Generating function in x: 1/((1-x)^2 (1-xy)^2 (1-x^2 y))"]
  B --> C["Put y = z^2, t = (z+1/z)/2:  z^-n R_n(z^2) = S_n(t)"]
  C --> D["S_n = (1/2) d/dt [ U_(a-1)(t) U_(b-1)(t) ]  (Chebyshev U)"]
  D --> E["U_(a-1) U_(b-1): all n+1 zeros real, in (-1,1)"]
  E --> F["Rolle: S_n has all n zeros t_j = cos(theta_j) in (-1,1)"]
  F --> G["Zeros of R_n are exp(+-2 i theta_j): all on |y| = 1"]
  H["Conjectures 2 and 3: inverted coefficients"] --> I["Rows are symmetric and increase toward the middle"]
  I --> J["Inverted rows: symmetric, positive, DEcrease toward the middle"]
  J --> K["Theorem C (Chen 1995): P = Q + Q*, Q has its zeros in the disk (Enestrom-Kakeya)"]
  K --> L["All zeros on |z| = 1"]
```

---

## 1. Proof of Conjecture 1 (A115262)

**Notation.**
- $U_k$ is the Chebyshev polynomial of the second kind. It is defined by $\sum_{k\ge0}U_k(t)x^k=\dfrac{1}{1-2tx+x^2}$, and it satisfies $U_k(\cos\theta)=\dfrac{\sin((k+1)\theta)}{\sin\theta}$.
- $[x^n]F$ means "the coefficient of $x^n$ in the power series $F$".

**Step 1 (generating function).** Put $U(i,j)=\sum_{m=0}^{\min(i,j)}(i-m+1)(j-m+1)$, so that $T(n,k)=U(k,n-k)$. Write $i=m+a$ and $j=m+b$ with $a,b\ge0$. Then
$$\sum_{i,j\ge0}U(i,j)\,s^i t^j=\sum_{m\ge0}(st)^m\Big(\sum_{a\ge0}(a+1)s^a\Big)\Big(\sum_{b\ge0}(b+1)t^b\Big)=\frac{1}{(1-st)(1-s)^2(1-t)^2}.$$
Substitute $s=xy$ and $t=x$. The coefficient of $x^n$ collects the terms with $i+j=n$, so
$$\sum_{n\ge0}R_n(y)\,x^n=\frac{1}{(1-x)^2(1-xy)^2(1-x^2y)} =: F(x,y).$$

**Step 2 (moving to the circle).** Let $z$ be a formal variable. Replace $x$ by $x/z$ and $y$ by $z^2$:
$$F\!\left(\tfrac{x}{z},z^2\right)=\frac{1}{(1-\tfrac{x}{z})^2(1-xz)^2(1-x^2)}=\frac{1}{(1-x^2)\,\big(1-2tx+x^2\big)^2},\qquad t:=\frac{z+z^{-1}}{2}.$$
(Indeed $(1-\tfrac{x}{z})(1-xz)=1-x(z+z^{-1})+x^2$.) Compare the coefficients of $x^n$:
$$z^{-n}R_n(z^2)=S_n(t),\qquad S_n(t):=[x^n]\,\frac{1}{(1-x^2)(1-2tx+x^2)^2}. \tag{1}$$
This is an identity between Laurent polynomials in $z$. Here $S_n$ is a polynomial in $t$ with real coefficients.

**Step 3 (derivative).** Define $V_m(t):=[x^m]\,\dfrac{1}{(1-x^2)(1-2tx+x^2)}$. Then
$$\frac{\partial}{\partial t}\,\frac{1}{(1-x^2)(1-2tx+x^2)}=\frac{2x}{(1-x^2)(1-2tx+x^2)^2},$$
and comparing the coefficients of $x^{n+1}$ gives
$$S_n(t)=\tfrac12\,V_{n+1}'(t). \tag{2}$$

**Step 4 ($V_m$ is a product of two Chebyshev polynomials).** Expand $\frac{1}{1-x^2}=\sum_c x^{2c}$. Then $V_m=\sum_{c=0}^{\lfloor m/2\rfloor}U_{m-2c}$.

Take $\theta\in(0,\pi)$. Then $\sin\theta\,V_m(\cos\theta)=\sum_c\sin((m+1-2c)\theta)$. Multiply by $2\sin\theta$ and use $2\sin\alpha\sin\theta=\cos(\alpha-\theta)-\cos(\alpha+\theta)$. The sum telescopes:
$$2\sin^2\theta\;V_m(\cos\theta)=\cos(\varepsilon\theta)-\cos((m+2)\theta)=2\sin(a\theta)\sin(b\theta).$$
Here $\varepsilon=m-2\lfloor m/2\rfloor\in\{0,1\}$, $a=\lfloor\tfrac{m+2}{2}\rfloor$ and $b=\lceil\tfrac{m+2}{2}\rceil$, so $a+b=m+2$ and $b-a=\varepsilon$. Hence
$$V_m(\cos\theta)=\frac{\sin a\theta}{\sin\theta}\cdot\frac{\sin b\theta}{\sin\theta}=U_{a-1}(\cos\theta)\,U_{b-1}(\cos\theta).$$
Two polynomials that agree on the whole interval $(-1,1)$ are equal. So
$$V_m=U_{a-1}\,U_{b-1}. \tag{3}$$

**Step 5 (all zeros of $S_n$ are real and lie in $(-1,1)$).** Take $m=n+1$. Then $a=\lfloor\tfrac{n+3}{2}\rfloor$, $b=\lceil\tfrac{n+3}{2}\rceil$ and $a+b=n+3$.
- $U_{a-1}$ has the $a-1$ simple zeros $\cos(j\pi/a)$ for $j=1,\dots,a-1$, all in $(-1,1)$. The same holds for $U_{b-1}$.
- So $V_{n+1}$ is a real polynomial of degree $(a-1)+(b-1)=n+1$, and all $n+1$ of its zeros (counted with multiplicity) are real and lie in $(-1,1)$.

Rolle's theorem with multiplicities then applies. Let $r_1<\dots<r_s$ be the distinct zeros of $V_{n+1}$, with multiplicities $\mu_i$ adding up to $n+1$.
- $V'_{n+1}$ has a zero of multiplicity $\mu_i-1$ at each $r_i$.
- $V'_{n+1}$ also has a zero strictly between each pair $r_i,r_{i+1}$.
- That makes at least $(n+1-s)+(s-1)=n=\deg V'_{n+1}$ zeros. So these are all the zeros, and every one is real and lies in $[r_1,r_s]\subset(-1,1)$.

By (2), $S_n$ has degree $n$ with leading coefficient $L=(n+1)2^n$, and
$$S_n(t)=L\prod_{j=1}^{n}(t-\cos\theta_j)\quad\text{with }\theta_j\in(0,\pi).$$

**Step 6 (back to $R_n$).** For $z\ne0$,
$$t-\cos\theta_j=\frac{(z-e^{i\theta_j})(z-e^{-i\theta_j})}{2z}.$$
So by (1),
$$R_n(z^2)=\frac{L}{2^n}\prod_{j=1}^{n}(z-e^{i\theta_j})(z-e^{-i\theta_j}).$$
Let $y_0$ be any zero of $R_n$. Then $y_0\neq0$, because $R_n(0)=T(n,0)=n+1$. Choose $z_0$ with $z_0^2=y_0$. Then $R_n(z_0^2)=0$, so $z_0=e^{\pm i\theta_j}$ for some $j$. Therefore $|y_0|=|z_0|^2=1$. $\blacksquare$

The proof also gives the zeros explicitly: they are $y=e^{\pm2i\theta_j}$, where $\cos\theta_j$ runs over the zeros of $\frac{d}{dt}\big[U_{a-1}(t)U_{b-1}(t)\big]$.

---

## 2. Proof of Conjectures 2 and 3 (inverted coefficients)

**Lemma A (Eneström–Kakeya).** If $0<a_0\le a_1\le\dots\le a_m$, then every zero of $A(z)=\sum_{k=0}^m a_kz^k$ satisfies $|z|\le1$.

*Proof.* Expand:
$$(1-z)A(z)=a_0+\sum_{k=1}^{m}(a_k-a_{k-1})z^k-a_mz^{m+1}.$$
Every difference $a_k-a_{k-1}$ is $\ge0$. Take $|z|>1$. Then
$$\Big|a_0+\sum_{k=1}^m(a_k-a_{k-1})z^k\Big|\le\Big(a_0+\sum_{k=1}^m(a_k-a_{k-1})\Big)|z|^m=a_m|z|^m<a_m|z|^{m+1}.$$
So $(1-z)A(z)\neq0$, and therefore $A(z)\ne0$. $\square$

**Lemma B (Cohn; Chen).** Let $Q$ be a real polynomial of exact degree $N\ge1$. Suppose all its zeros lie in $|z|\le1$, and at least one lies in $|z|<1$. Put $Q^*(z)=z^NQ(1/z)$. Then every zero of $Q+Q^*$ lies on $|z|=1$.

*Proof.* Write $Q(z)=c\prod_j(z-w_j)$. Then $Q^*(z)=c\prod_j(1-w_jz)$, and for every $j$
$$|1-\bar w_jz|^2-|z-w_j|^2=(1-|z|^2)(1-|w_j|^2).$$
- **Case $|z|>1$.** Each factor satisfies $|1-\bar w_jz|\le|z-w_j|$, with strict inequality when $|w_j|<1$, and $|z-w_j|>0$. Since the $w_j$ come in conjugate pairs, $\prod|1-w_jz|=\prod|1-\bar w_jz|$. So $|Q^*(z)|<|Q(z)|$.
- **Case $|z|<1$.** The inequalities reverse, and $Q^*(z)\neq0$ there. So $|Q(z)|<|Q^*(z)|$.

In both cases $Q(z)+Q^*(z)\ne0$. $\square$

**Theorem C (W. Chen, J. Math. Anal. Appl. 190 (1995)).** Let $P(z)=\sum_{k=0}^N p_kz^k$ with $N\ge1$. Suppose:
- $p_k=p_{N-k}>0$ for all $k$, and
- $p_h\le p_{h+1}\le\dots\le p_N$, where $h=\lceil N/2\rceil$.

That is, the coefficients are symmetric and positive, and they decrease toward the middle. Then all zeros of $P$ lie on $|z|=1$.

*Proof.* Define $q_k$:
- $q_k=0$ for $k<h$, and $q_k=p_k$ for $k>h$;
- $q_h=p_h/2$ if $N$ is even, and $q_h=p_h$ if $N$ is odd.

Then $q_k+q_{N-k}=p_k$ for every $k$. (For $N$ odd, exactly one of $k$ and $N-k$ is $\ge h$.) So $P=Q+Q^*$ with $Q(z)=\sum q_kz^k=z^hA(z)$.

The coefficients of $A$ are $q_h,q_{h+1},\dots,q_N$. They are positive and nondecreasing, so by Lemma A all zeros of $A$ lie in $|z|\le1$. The factor $z^h$ (note $h\ge1$) gives a zero at $0$, strictly inside the disk. Also $\deg Q=N$, because $q_N=p_N>0$. Lemma B now applies. $\square$

**Conjecture 2 (A115262).**
- Symmetry: $T(n,k)=T(n,n-k)$, because $U(i,j)=U(j,i)$.
- Closed form: for $0\le k\le n/2$, put $d=n-2k$. Then
$$T(n,k)=\sum_{s=1}^{k+1}s(s+d)=\frac{(k+1)(k+2)(3n+3-4k)}{6}>0.$$
- Increase to the middle: $T(n,k+1)-T(n,k)=(k+2)(n-1-2k)>0$ whenever $k+1\le n/2$.

So the inverted coefficients $1/T(n,k)$ are symmetric and positive, and they decrease toward the middle. Theorem C gives the result for every $n\ge1$. $\blacksquare$

**Conjecture 3 (A003991).** Write $\sum_{m=1}^n x^m/X(n,m)=x\,P(x)$ with $P(x)=\sum_{k=0}^{n-1}\dfrac{x^k}{(k+1)(n-k)}$. For $n\ge2$, $P$ is symmetric with positive coefficients. Moreover, $(k+2)(n-k-1)-(k+1)(n-k)=n-2k-2$, so the coefficients decrease toward the middle. Theorem C gives the result. $\blacksquare$

There is also a one-line version for A003991. Since $\frac{1}{(k+1)(n-k)}=\frac{1}{n+1}\big(\frac1{k+1}+\frac1{n-k}\big)$, we get $P=Q+Q^*$ with
$$Q(x)=\frac1{n+1}\sum_{k=0}^{n-1}\frac{x^k}{n-k}.$$
The coefficients of $Q$ strictly increase, so all zeros of $Q$ lie in $|x|<1$ (Lemma A, strict version), and Lemma B applies.

---

## 3. Prior work

Checked 24 Dec 2026. No earlier proof of Conjecture 1 for A115262 was found on the OEIS entry, arXiv, GitHub, Zenodo or the web. MathOverflow, Math StackExchange, Google Scholar and pending OEIS edits could not be searched.

- devvv1337, "Unit-circle zeros for the self-fusion of the odd numbers", 12 Dec 2026: the same method, for A202674. Other proofs for A202674: Hudi He ([PDF](https://oeis.org/A202674/a202674.pdf)) and Mounir Sy (Dec 2026).
- W. Chen, J. Math. Anal. Appl. 190 (1995), 714-724: the general theorem behind Conjectures 2 and 3.
- Y. Choo (2011) and benjanx-coder (21 Dec 2026): Conjecture 3.

## 4. Computer check

`verify_unit_circle.py` (needs `sympy` and `mpmath`; takes about 20 minutes) checks the closed form for $T(n,k)$ and identities (1) and (2) symbolically for $n = 0..40$. It also computes every zero of all four polynomial families for $n = 1..80$ at 60 digits. The largest deviation of $|\text{zero}|$ from 1 is $7.8 \times 10^{-62}$.
