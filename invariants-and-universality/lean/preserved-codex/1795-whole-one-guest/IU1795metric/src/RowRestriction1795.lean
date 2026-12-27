import InternalMetric1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

variable (L : Rules c W N) {x₀ y₀ : S.{u}} {s₀ : Finset (Site W)}
variable {E : Digit.{u} k → Site W}
open scoped Classical

theorem partAt (c : Frame V m) (b : TableBank H C N Θ J I Z r₀ bank)
    (sl : Slice V n Θ S₀ F₀) (edge : pairSet n T ∈ bank)
    (h : Bundle O Θ V bank a d) (v : cell n t w ∈ d) :
    ∃ r ∈ V, Normalize.sub r F₀ ∧ Piece V n Θ S₀ T w r ∧
      ∀ z, cell n z w ∈ d → z ∈ r := by
  obtain ⟨T',_,e,s,hs,f,hf,q,w',_,r,hr,g,p,h⟩ := h
  obtain ⟨_,_,u⟩ := h _ v
  obtain ⟨en,_,ew⟩ := cellEq u
  have et := unique b.fn e ((shift en).mp edge)
  have q' : SliceSpec V n Θ s f := by
    simpa only [SliceSpec,FullFunctions,SetFunction,FaceAt,Deleted,PSet.Mem.congr_right en] using q
  obtain ⟨es,ef⟩ := sliceUnique c hs hf q' sl
  refine ⟨r,hr,fun z hz => (PSet.Mem.congr_right ef).mp (g _ hz),?_,?_⟩
  · rcases p with h|⟨x,hx,y,hy,ty,v,l⟩
    · exact .inl h
    refine .inr ⟨x,(PSet.Mem.congr_right es).mp hx,_,hy,(PSet.Mem.congr_right et).mp ty,
      fun g => v ((PSet.Mem.congr_left ew).mp g),?_⟩
    intro t ht
    obtain ⟨i,hi,m⟩ := l _ ht
    exact ⟨_,(PSet.Mem.congr_right en).mpr hi,by
      simpa only [Deletion,Transport.Cut,PSet.Mem.congr_right en] using m⟩
  intro z hz
  obtain ⟨_,p,u⟩ := h _ hz
  exact (PSet.Mem.congr_left (cellEq u).2.1).mpr p

theorem restrictRow (law : L.good = Bundle O Θ V bank)
    (b : TableBank H C N Θ J I Z r₀ bank)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (edge : pairSet (N.tick k) T ∈ bank)
    (hx : x₀ ∈ S₀) (row : RowFaces V N k Θ F₀ x₀ l)
    (shape : ∀ i, (rep (E i)).Equiv (cell (N.tick k) (l i) w))
    (ty : pairSet x₀ y₀ ∈ T) (mark : w ∈ y₀) (h : allowed L s₀) :
    (Finset.univ.image E ∩ s₀).card ≤ 1 := by
  obtain ⟨n,_,d,_,p,r⟩ := h
  rw [law] at p
  apply Finset.card_le_one.mpr
  intro x hx' y hy'
  obtain ⟨u,s⟩ := Finset.mem_inter.mp hx'
  obtain ⟨v,t⟩ := Finset.mem_inter.mp hy'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp v
  have a := (PSet.Mem.congr_left (shape i)).mp (r _ s)
  have z := (PSet.Mem.congr_left (shape j)).mp (r _ t)
  obtain ⟨_,_,_,part,h⟩ := partAt c b sl edge p a
  exact congrArg E (markedSeparate c sl hx row (b.missed _ _ edge _ _ sl).1 ty mark part
    (h _ a) (h _ z))

end IU1795.Ordinary.Fourth
end
