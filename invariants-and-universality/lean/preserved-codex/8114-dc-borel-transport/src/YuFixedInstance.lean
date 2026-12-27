import YuUniform

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Program
variable {f : Real M → Real M} {F W : M.obj}

theorem closed_cone (dc : DC M) (law : ConeLaw f)
    {U : Real M} {k a : N M} (l : a < pow k) (w : Cap U k a) :
    ∃ c, ∀ x, TLe c x → ∃ r, degree (f x) = degree r ∧ ¬ OpenAt U 0 r := by
  obtain ⟨A,D,s,t,v,u,e,z⟩ := saturation_full l w
  obtain ⟨c,h⟩ := (law A s (coded_congr _ (saturation_code dc U) v) u).mpr ⟨D,t,e,z⟩
  exact ⟨c,fun x p => (v _).mp (h x p)⟩

theorem positive_hit (dc : DC M) (law : ConeLaw f)
    (m : ∀ x r, Member M F x r ↔ degree (f x) = degree r)
    (c U : Real M) {k a : N M} (l : a < pow k) (w : Cap U k a) :
    ∃ x r, TLe c x ∧ Member M F x r ∧ ¬ OpenAt U 0 r := by
  obtain ⟨b,h⟩ := closed_cone dc law l w
  obtain ⟨r,j,v⟩ := h _ (join_l b c)
  exact ⟨_,r,join_r b c,(m _ _).mpr j,v⟩

theorem outer_one (dc : DC M) (law : ConeLaw f)
    (m : ∀ x r, Member M F x r ↔ degree (f x) = degree r)
    (k a : N M) : OuterCap M F k a ↔ pow k ≤ a := by
  constructor
  · rintro ⟨c,U,b,t⟩
    apply (total _ _).resolve_right
    intro l
    obtain ⟨x,r,v,h,p⟩ := positive_hit dc law m c U l t
    exact p (b x v r h)
  intro z
  let V : Real M := ⟨M.omega,fun _ p => p⟩
  refine ⟨V,V,fun _ _ r _ => ⟨Cyl r 0,(cp 0 (Cyl r 0)).ok,own _ _⟩,fun n => ?_⟩
  exact ll (stretch_mono k (charge_le V 0 n))
    (by rw [scaled_pow]; exact stretch_mono n z)

theorem delta_one (dc : DC M) (law : ConeLaw f)
    (m : ∀ x r, Member M F x r ↔ degree (f x) = degree r)
    (k a : N M) : Delta M F k a ↔ pow k < a := by
  constructor
  · rintro ⟨t,b,l,q⟩
    have h := llt ((outer_one dc law m _ _).mp q) l
    rw [show pow (plus k t) = stretch (pow k) t from stretch_assoc 1 k t] at h
    exact (split_lt _ _).resolve_right (fun p => ir _ (tll h (stretch_mono t p)))
  intro h
  refine ⟨0,pow k,by rwa [stretch_zero],(outer_one dc law m _ _).mpr ?_⟩
  rw [p0]; exact refl _

structure FixedInstance (f : Real M → Real M) (F W : M.obj) : Prop where
  family : FamilyOf f F
  members : ∀ x r, Member M F x r ↔ degree (f x) = degree r
  incidence : BorelIncidence M F
  sections : Sections M F
  enumeration : ∃ G H, LN.Enumeration (Witnesses M F) G H
  outer : ∀ k a, OuterCap M F k a ↔ pow k ≤ a
  cut : ∀ k a, Delta M F k a ↔ pow k < a
  board : Board M F (S 1) (ev 1) W
  payoff : HasEvaluation (playBasis M) (WinSet M W)
  no_block : ¬ ∃ s, Inside s ∧ Blocks M F (S 1) (ev 1) s

theorem fixed_instance (dc : DC M) (h : RealMap f) (i : Invariant f) (law : ConeLaw f) :
    ∃ F W, FixedInstance f F W := by
  obtain ⟨F,a,b⟩ := classes h.1 i
  obtain ⟨t,j,q⟩ := incidence dc h b
  obtain ⟨W,m,g⟩ := payoff_codes dc F t j (S 1) (ev 1)
  refine ⟨F,W,a,b,t,j,q,outer_one dc law b,delta_one dc law b,m,g,?_⟩
  rintro ⟨s,u,w⟩
  exact ir _ (tll (three_quarters M) ((outer_one dc law b _ _).mp (block_gives_cover u w)))

theorem winning_board_client (dc : DC M) (h : RealMap f) (i : Invariant f)
    (l : ConeLaw f) (e : FixedInstance f F W) (w : Wins M W True ∨ Wins M W False) :
    Yu M ∧ Uniform M := by
  have y := fixed_client dc h i l e.family (board_decided e.board w)
  exact ⟨y,Y_implies_U dc y⟩

theorem B_alternatives (dc : DC M) (b : BTest M) :
    (Yu M ∧ Uniform M) ∨
    ∃ f F W, RealMap f ∧ Invariant f ∧ ConeLaw f ∧ FixedInstance f F W ∧
      ¬Decided M F (S 1) (ev 1) ∧ ¬Wins M W True ∧ ¬Wins M W False := by
  obtain ⟨f,h,i,l⟩ := b
  obtain ⟨F,W,e⟩ := fixed_instance dc h i l
  by_cases a : Decided M F (S 1) (ev 1)
  · have y := fixed_client dc h i l e.family a
    exact .inl ⟨y,Y_implies_U dc y⟩
  exact .inr ⟨f,F,W,h,i,l,e,a,fun w => a (board_decided e.board (.inl w)),
    fun w => a (board_decided e.board (.inr w))⟩

end IU8114.Transport
