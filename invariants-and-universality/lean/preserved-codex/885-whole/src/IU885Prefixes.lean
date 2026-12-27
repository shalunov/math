import IU885Envelope

/-! All output prefixes, with their exact pushforward preimages and common
factor two, at every internal ordinal length. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ F R g C A x y B i m r G D : M}

theorem Origin.borel (v : JointSeries C g F R) (k : i ∈ₘ ωₘ) (a : Origin R i r A) :
    IU845.Borel ωₘ (power ωₘ) A := by
  obtain ⟨m,t⟩ := v.1.2.1 i k
  obtain ⟨_,_,b⟩ := (v.prefix t a).band
  exact b.borel (v.1.val t).2

theorem Origin.mass (h : RepresentativeLaw Q p W ρ) (v : JointSeries C g F R)
    (k : i ∈ₘ ωₘ) (a : Origin R i r A) : ∃ x, edge ρ A x :=
  h.law.1.get (a.borel v k)

theorem all_limits (h : RepresentativeLaw Q p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (t : edge F i m) (a : Origin R i r A) (e : edge ρ A x) :
    LimitAt i m x := by
  let P := fun i => ∀ m r A x, edge F i m → Origin R i r A → edge ρ A x → LimitAt i m x
  suffices w : ∀ i, i ∈ₘ ωₘ → P i from w _ (v.1.val t).1 m r A x t a e
  refine omega_induction P (by iu884_formula) ?_ ?_
  · intro m r A x j _ y
    obtain rfl := v.1.2.2 _ _ _ j v.2.1
    have z : (0 : Amount M).val = ∅ₘ :=
      IU822Internal.zf_zero_unique (zf822 M) (Num.is_zero (zf822 M)) zero
    suffices l : LimitAt ∅ₘ (0 : Amount M).val x from z ▸ l
    apply (limit_iff zero_nat).mpr
    intro u
    have b := (lt_one _).mp (price_small (h.law.1.pair y).2 u)
    change (0+(0 : Amount M).next).val ∈ₘ (card (power (∅ₘ : M)) * (0 : Amount M).next).val at b
    rw [count_power_zero,one_mul,zero_add] at b
    exact mem_irrefl _ b
  intro i k ih n r Y y j o z
  obtain ⟨B,b⟩ := v.2.2.1.1.2.1 i k
  obtain ⟨m,n',l,j',_,w,s⟩ := v.2.2.2 _ _ b
  obtain rfl := v.1.2.2 _ _ _ j j'
  let α : Amount M := ⟨m,nat822.mpr (v.1.val l).2⟩
  let β : Amount M := ⟨n,nat822.mpr (v.1.val j).2⟩
  obtain ⟨A,q⟩ := origin R i r
  obtain ⟨x,f⟩ := q.mass h v k
  obtain ⟨Z,u,c⟩ := q.step v.2.2.1 o b
  have p' := Trial.bound (a:=α) d s (v.prefix l q) u c f z h
  exact limit_step (a:=α) (b:=β) k w p' (h.law.1.pair f).2 (h.law.1.pair z).2
    (ih m r A x l q f)

theorem cell_bound (h : RepresentativeLaw Q p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (k : i ∈ₘ ωₘ) (a : Origin R i r A) (e : edge ρ A x) :
    ¬code (⟨2,card (power i),count_power_pos k⟩ : Price M) ∈ₘ x := by
  obtain ⟨m,t⟩ := v.1.2.1 i k
  let b : Amount M := ⟨m,nat822.mpr (v.1.val t).2⟩
  have q := (limit_iff (a:=b) k).mp (all_limits h d v t a e)
  exact fun u => q (price_down (h.law.1.pair e).2 u (envelope_le _ _))

theorem pre_cell (g' : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y)
    (c : IU845.Cylinder (power ωₘ) i r B) (a : Origin R i r A) :
    IU845.Pre (power ωₘ) G B A := by
  intro x
  change x ∈ₘ A ↔ x ∈ₘ power ωₘ ∧ ∃ y, edge G x y ∧ y ∈ₘ B
  rw [a]
  constructor
  · rintro ⟨tx,l⟩
    have u := power_spec.mpr tx
    obtain ⟨y,w⟩ := g'.2.1 x u
    exact ⟨u,y,w,(c _).mpr ⟨(g'.val w).2,fun j hj => (l j hj).trans (t _ _ w j).symm⟩⟩
  rintro ⟨u,y,w,z⟩
  exact ⟨power_spec.mp u,fun j hj => (((c _).mp z).2 j hj).trans (t _ _ w j)⟩

theorem pushed_cylinder_bound (h : RepresentativeLaw Q p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (g' : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (k : i ∈ₘ ωₘ)
    (c : IU845.Cylinder (power ωₘ) i r B) :
    ∃ A x, IU845.Pre (power ωₘ) G B A ∧ edge ρ A x ∧
      ¬code (⟨2,card (power i),count_power_pos k⟩ : Price M) ∈ₘ x := by
  obtain ⟨A,a⟩ := origin R i r
  obtain ⟨x,b⟩ := a.mass h v k
  exact ⟨A,x,pre_cell g' t c a,b,cell_bound h d v k a b⟩

