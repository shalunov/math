import NeemanOriginHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}}

/-- The copy-down data before attempting the search. The supplied
enumeration and the marked pair are part of the result. The outer
restriction k is not asserted to be in the receiving carrier. -/
structure Selected (M : ZFCModel.{0}) (P A e D ρ φ B σ j α H : M.obj) : Prop where
  stage : Stage M P
  inside : M.mem A P
  register : M.mem e P
  enumerates : M.Map e M.omega A ∧ M.Onto e M.omega A
  lower : M.sub B P
  history : History M P (M.app j α) (M.app j H)
  level : M.atPair (M.app j H) (M.app j α) (M.app j A)
  strict : M.mem (M.app j A) P
  trans : M.isTrans (M.app j A)
  sourceCodes : ∀ n, M.mem n M.omega → ∃ U, M.mem U P ∧ codes M n A U
  targetCodes : ∀ n, M.mem n M.omega → ∃ U, M.mem U P ∧ codes M n (M.app j A) U
  anchor : ∃ τ k, M.mem τ P ∧ M.mem τ B ∧ M.Map τ D B ∧ M.sub τ σ ∧
    Elementary M A (M.app j A) k ∧ M.sub τ k ∧ M.app k ρ = φ ∧
    (∀ x, M.mem x A → M.app k x = M.app j x) ∧
    (∀ x, M.mem x D → M.app τ x = M.app σ x ∧ M.app τ x = M.app j x)

variable {Q Z Y N X T R P G j i π σ κ E F ρ L I V B D J α H A e S W : M.obj}

/-- Q = P_k, Z = M_k|α_k, Y = M_n|α_n, N = M_(n+1)|γ,
X = P_n. The low evaluation graph I lives in Y. V and B are its
source and range. The two tables E,F are shifted by σ, whereas
the representing functions in the copy rule are shifted by π. -/
theorem selected_rank_anchor
    (c : Carrier M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) T R P G)
    (q : Local M Q) (hx : Stage M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (ultra : Elementary M Z N i) (outer : Elementary M N P j)
    (issuer : Elementary M Y X σ) (sx : M.mem σ X)
    (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ) (sy : M.mem (M.succ ρ) Y)
    (src : History M N α H) (ha : M.atPair H α A) (sn : M.mem (M.succ α) N)
    (drop : M.mem ρ α) (low : M.atPair H ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (rect : Rectangles M Q (M.app σ κ) (M.app σ E) (M.app σ F))
    (kq : M.mem (M.app σ κ) Q) (lq : M.mem (M.app σ L) Q) (tl : M.isTrans (M.app σ L))
    (stock : LowTerms M Q (M.app σ κ) (M.app σ L) (M.app σ ρ) (M.app σ E) (M.app σ V))
    (vy : M.mem V Y) (by' : M.mem B Y) (fy : M.mem F Y) (iy : M.mem I Y)
    (m : M.Map I V B) (o : M.Onto I V B) (t : M.isTrans B)
    (read : BinaryRecord M F I)
    (small : ∀ x, M.mem x D ∨ x = ρ →
      ∃ f a, M.mem f S ∧ M.mem a W ∧ M.atPair I (M.ordered f a) x)
    (agree : ∀ f, M.mem f S → M.app π f = M.app σ f)
    (copy : ∀ f a x, M.mem f S → M.mem a W → M.atPair I (M.ordered f a) x →
      M.atPair G (M.ordered (M.app π f) (M.app σ a)) (M.app j x)) :
    Selected M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α H := by
  have ty := old.hist.trans
  have oy := ty _ old.hist.height _ wr
  have hy := hx.toLocal.down issuer ty oy
  have hp := (through_predecessor q pred tz wz ultra src.trans outer c.trans).2
  obtain ⟨win,sub⟩ := copied_window c rect q kq lq tl stock issuer hy.toFiniteCore
    hx.trans vy by' fy iy m o t read
  have db : M.sub D B := by
    intro x xd
    obtain ⟨_,_,_,_,a⟩ := small x (.inl xd)
    exact (pair_domain m a).2
  have down : M.sub (M.app σ D) P :=
    fun _ h => sub _ ((issuer.sub_iff ty hx.trans old.inner by').mpr db _ h)
  have both : ∀ x, M.mem x D ∨ x = ρ → M.app j x = M.app σ x := by
    have small' : ∀ x, M.mem x (M.adjoin D ρ) →
        ∃ f a, M.mem f S ∧ M.mem a W ∧ M.atPair I (M.ordered f a) x :=
      fun x h => small x ((M.adjoin_iff _ _ _).mp h)
    exact fun x h => c.agree_low win issuer ty hx.trans iy small' agree copy x
      ((M.adjoin_iff _ _ _).mpr h)
  obtain ⟨r,w⟩ := regular_image old wr issuer hx.trans sy
  have lc := source_below r hx.toFragment w hx.countable
  have sp : Stage M P := ⟨hp,source_mono lc down⟩
  have tr := src.transitive (at_top _ _) ha
  obtain ⟨ax,ex⟩ := hx.countable _ _ me onto tr
  have da := (src.below (at_top _ _) ha drop low).1
  obtain ⟨ab,eb,τ,tb,mt,ts,ev⟩ := issuer_anchor hx.toFragment r w ax ex me onto tr da
    (old.ordinals _ wr) issuer ty old.inner sx rfl
  obtain ⟨hh,level,ap,tp,k,ek,f⟩ := shifted_restriction src ha sn outer c.trans
  have ra : M.mem ρ A := by
    have rn := src.trans _ src.height _ drop
    exact (src.read (at_top _ _) ha rn).mpr ⟨ρ,drop,D,low,old.ordinals⟩
  refine ⟨sp,down _ ab,down _ eb,⟨me,onto⟩,down,hh,level,ap,tp,
    fun _ nw => hp.all_codes nw (down _ ab),fun _ nw => hp.all_codes nw ap,
    τ,k,down _ tb,tb,mt,ts,ek,?_,(f _ ra).trans (both _ (.inr rfl)),f,fun x xd =>
      ⟨ev _ xd,(ev _ xd).trans (both _ (.inl xd)).symm⟩⟩
  intro p pt
  obtain ⟨x,xd,rfl⟩ := mt.1 _ pt
  rw [ev _ xd,←both _ (.inl xd),←f _ (tr _ da _ xd)]
  exact (ek.1.2 _ (tr _ da _ xd)).2

end IU13B1.Neeman
