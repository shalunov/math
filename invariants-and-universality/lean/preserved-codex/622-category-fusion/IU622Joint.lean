import IU622KU
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/-- Use the low projection of the test index as a flag. Both kinds of
output may then be treated on the very same pair of Cantor copies. -/
theorem zip_codes {A B : M.obj} (a : Dense (M:=M) A) (b : Dense (M:=M) B) :
    ∃ W, Dense (M:=M) W ∧
      (∀ m j w : N M, Cell W m (cp 0 j) w → Cell A m j w) ∧
      (∀ m j w : N M, Cell W m (cp 1 j) w → Cell B m j w) := by
  let test := fun m j w : N M =>
    (lo j = 0 ∧ Cell A m (hi j) w) ∨ (lo j ≠ 0 ∧ Cell B m (hi j) w)
  let p := fun z => ∃ m j w : N M, z = M.ordered (cp m j).v w.v ∧ test m j w
  have d : D (base M) p := by
    unfold p test Cell Sets.atPair
    fd
  obtain ⟨W,hW⟩ := sep (M.power (M.power M.omega)) d
  have e : ∀ m j w : N M, Cell W m j w ↔ test m j w := by
    intro m j w
    constructor
    · intro g
      obtain ⟨_,m',j',w',q,k⟩ := (hW _).mp g
      obtain ⟨e₁,e₂⟩ := op_inj q
      obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e₁)
      have ww : w = w' := N.ext e₂
      subst w'
      exact k
    · exact fun t => (hW _).mpr ⟨nat_pair_bound _ _,m,j,w,rfl,t⟩
  refine ⟨W,?_,?_,?_⟩
  · intro m j v
    by_cases u : lo j = 0
    · obtain ⟨w,h,f⟩ := a m (hi j) v
      exact ⟨w,(e _ _ _).mpr (.inl ⟨u,h⟩),f⟩
    · obtain ⟨w,h,f⟩ := b m (hi j) v
      exact ⟨w,(e _ _ _).mpr (.inr ⟨u,h⟩),f⟩
  · intro m j w h
    simpa [test] using (e _ _ _).mp h
  · intro m j w h
    simpa [test,nz] using (e _ _ _).mp h

theorem include_code {u : IU622.Mode} {L : IU622.Data (native M) u} {A W : M.obj}
    (a : AvoidanceCode L A) (d : Dense (M:=M) W) (i : N M)
    (e : ∀ m j w, Cell W m (cp i j) w → Cell A m j w) :
    AvoidanceCode L W := by
  refine ⟨d,?_⟩
  intro m x y hx hy h
  obtain ⟨j,k⟩ := a.2 m x y hx hy h
  exact ⟨cp i j,fun w hw => k w (e m j w hw)⟩

theorem joint_common_omission (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (same : L.C = H.C)
    (ad : AD M) (ord : OrderedUnions M H.C) :
    ∃ P K S₁ T₁ S₂ T₂, Omission H P K S₁ T₁ ∧ Omission L P K S₂ T₂ := by
  have ord' : OrderedUnions M L.C := by rw [same]; exact ord
  obtain ⟨A,a⟩ := four_unions H ad ord (countable_KU ad H.cantor)
  obtain ⟨B,b⟩ := four_unions L ad ord' (countable_KU ad L.cantor)
  obtain ⟨W,d,f,g⟩ := zip_codes a.1 b.1
  obtain ⟨P,K,s⟩ := split_generic (M:=M) (C:=H.C) H.cantor d
  have s' : GoodSplit M L.C W P K := by rw [same]; exact s
  obtain ⟨S₁,T₁,h⟩ := read_split H (include_code a d 0 f) s
  obtain ⟨S₂,T₂,k⟩ := read_split L (include_code b d 1 g) s'
  exact ⟨P,K,S₁,T₁,S₂,T₂,h,k⟩

end IU622F
