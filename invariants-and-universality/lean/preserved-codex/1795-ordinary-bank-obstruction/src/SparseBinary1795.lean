import SparseValues1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {W U₀ a b d t v w s f : S.{u}}
  {F : Type} [Fintype F] [Zero F]

def Computes (N : Clock O) (op : F → F → F) (v w x : S.{u}) (k : F) :=
  ∃ i j : F, Value N v x i ∧ Value N w x j ∧ op i j = k

theorem exFinite {E : Type} [Fintype E] (p : Ordinary.T c R x)
    {q : E → A → Prop} (d : ∀ i, D c R (q i)) :
    D c R (fun w => ∃ i, q i w) := by
  let e := Fintype.equivFin E
  exact (existsFinD p (p := fun i => q (e.symm i)) (fun i => d _)).iff
    fun _ => ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨e i,by simpa⟩⟩

theorem computesD (ho : O ∈ V) (op : F → F → F) (p : Ordinary.T c R x)
    (q : Ordinary.T c R y) (r : Ordinary.T c R z) (k : F) :
    D c R (fun s => Computes N op (x s) (y s) (z s) k) := by
  unfold Computes
  refine exFinite p (fun i => exFinite p (fun j =>
    (valueD ho p r i).and ((valueD ho q r j).and ?_)))
  by_cases h : op i j = k
  · exact (p.eq p).iff fun _ => iff_of_true (.refl _) h
  exact (p.eq p).neg.iff fun _ => iff_of_false (fun t => t (.refl _)) h

theorem computeAt (op : F → F → F) (down : ∀ n ∈ O, Normalize.sub n O)
    (u : Vector V W N F v) (r : Vector V W N F w) (a : S.{u}) :
    ∃! k, Computes N op v w a k := by
  obtain ⟨i,h,l⟩ := u.atKey down a
  obtain ⟨j,g,d⟩ := r.atKey down a
  refine ⟨_,⟨i,j,h,g,rfl⟩,?_⟩
  rintro k ⟨p,q,hp,hq,rfl⟩
  rw [l p hp,d q hq]

def Pointwise (N : Clock O) (W : S.{u}) (op : F → F → F) (v w z : S.{u}) :=
  ∀ x ∈ W, ∀ k : F, Value N z x k ↔ Computes N op v w x k

theorem binaryTotal (c : Frame V m) (ho : O ∈ V) (hw : W ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O)
    (op : F → F → F) (zero : op 0 0 = 0)
    (hv : v ∈ V) (hw' : w ∈ V) (u : Vector V W N F v) (r : Vector V W N F w) :
    ∃ z ∈ V, Vector V W N F z ∧ Pointwise N W op v w z := by
  have h := computeAt op down u r
  obtain ⟨s,hs,e⟩ := separate c hw (fun x => ¬Computes N op v w x 0)
    (computesD ho op (con c hv) (con c hw') (var c) 0).neg
  have g : Normalize.sub s W := fun _ hx => ((e _).mp hx).1
  have fin : FiniteIn V O s := by
    obtain ⟨_,_,_,left,f,l⟩ := u
    obtain ⟨_,_,_,right,b,d⟩ := r
    refine finiteSubUnion N c ho down hs left right (fun x hx => ?_)
    by_contra! z
    exact ((e x).mp hx).2 ⟨0,0,(valueIff f l).mpr (.inl ⟨rfl,z.1⟩),
      (valueIff b d).mpr (.inl ⟨rfl,z.2⟩),zero⟩
  let p (x y : S.{u}) := ∃ i : F, Computes N op v w x i ∧ y.Equiv (token N i)
  have rel : Relation c p := by
    intro A R x y a b
    unfold p
    exact exFinite a fun i => (computesD ho op (con c hv) (con c hw') a i).and
      (b.eq (con c (c.down ho (N.mem (Fintype.equivFin F i).val))))
  have maps : MapsTo s (N.tick (Fintype.card F)) p := by
    intro x _
    obtain ⟨k,b,d⟩ := h x
    refine ⟨⟨_,tokenIn N k,k,b,.refl _⟩,?_⟩
    rintro _ _ _ _ ⟨i,hi,u⟩ ⟨j,hj,r⟩
    rw [d _ hi] at u
    rw [d _ hj] at r
    exact u.trans r.symm
  obtain ⟨z,hz,fn,l⟩ := rel.graph hs (c.down ho (N.mem _)) maps
  have q (x) (hx : x ∈ s) (i : F) :
      pairSet x (token N i) ∈ z ↔ Computes N op v w x i := by
    rw [l x hx _ (tokenIn N i)]
    exact ⟨fun ⟨_,a,b⟩ => tokenInj b ▸ a,fun a => ⟨i,a,.refl _⟩⟩
  have nz := fun x hx t => ((e x).mp hx).2 ((q x hx 0).mp t)
  refine ⟨z,hz,⟨s,hs,g,fin,fn,nz⟩,fun x hx i => ?_⟩
  rw [valueIff fn nz]
  by_cases a : x ∈ s
  · simpa only [a,not_true_eq_false,and_false,false_or] using q x a i
  have b : Computes N op v w x 0 := of_not_not fun t => a ((e x).mpr ⟨hx,t⟩)
  exact ⟨fun j => (j.resolve_right (fun t => a (typed fn t).1)).1.symm ▸ b,
    fun t => .inl ⟨(h x).unique t b,a⟩⟩

end IU1795.Ordinary.Transport
end
