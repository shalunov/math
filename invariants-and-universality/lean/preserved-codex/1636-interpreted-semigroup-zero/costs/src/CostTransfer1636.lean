import CostRecords1636

/-! A common record supplies the same map on the carrier for both
operations. Totality of the first operation recovers every carrier point. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {X Y F G B C J K R t i j k : Obj U}

def HasTriple {V : Ultra A} (J F i j k : Obj V) :=
  ∃ x y z, App F x y z ∧ Edge J x i ∧ Edge J y j ∧ Edge J z k

theorem mark_at {s : Obj U} :
    Mark J F t (opair (opair s i) (opair j k)) ↔ s = t ∧ HasTriple J F i j k := by
  constructor
  · rintro ⟨x,y,z,h,a,b,c,hx,hy,hz,e⟩
    obtain ⟨e1,e2⟩ := (opair_eq U).mp e
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e1
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e2
    exact ⟨rfl,x,y,z,h,hx,hy,hz⟩
  · rintro ⟨rfl,x,y,z,h,hx,hy,hz⟩
    exact ⟨x,y,z,h,i,j,k,hx,hy,hz,rfl⟩

def Copies {V : Ultra A} (J F K B : Obj V) :=
  ∀ i j k, HasTriple J F i j k → HasTriple K B i j k

theorem same_record (a : Arr J X (reals U)) (h : Record J F G R) (p : Record K B C R) :
    Copies J F K B ∧ Copies J G K C := by
  have eq (s : Obj U) (hs : s ∈ reals U) (i j k : Obj U)
      (hi : i ∈ reals U) (hj : j ∈ reals U) (hk : k ∈ reals U) :
      (s = null U ∧ HasTriple J F i j k ∨ s = naturals U ∧ HasTriple J G i j k) ↔
      (s = null U ∧ HasTriple K B i j k ∨ s = naturals U ∧ HasTriple K C i j k) := by
    let q := opair (opair s i) (opair j k)
    have hq : q ∈ Quad (reals U) := (pair_iff U ..).mpr
      ⟨(pair_iff U ..).mpr ⟨hs,hi⟩,(pair_iff U ..).mpr ⟨hj,hk⟩⟩
    simpa only [and_iff_right hq,q,mark_at] using (h q).symm.trans (p q)
  constructor
  · rintro i j k ⟨x,y,z,e,ex,ey,ez⟩
    have r := eq _ (tag_empty U) i j k (a.bounds ex).2 (a.bounds ey).2 (a.bounds ez).2
    exact ((r.mp (.inl ⟨rfl,x,y,z,e,ex,ey,ez⟩)).resolve_right fun b => tag_ne U b.1).2
  · rintro i j k ⟨x,y,z,e,ex,ey,ez⟩
    have r := eq _ (tag_full U) i j k (a.bounds ex).2 (a.bounds ey).2 (a.bounds ez).2
    exact ((r.mp (.inr ⟨rfl,x,y,z,e,ex,ey,ez⟩)).resolve_left fun b => tag_ne U b.1.symm).2

def Matches {V : Ultra A} (J K L : Obj V) :=
  ∀ x y, Edge L x y → ∃ i, Edge J x i ∧ Edge K y i

theorem matching (a : Inj J X (reals U)) (b : Inj K Y (reals U))
    (f : Binary X F) (c : Copies J F K B) :
    ∃ L, Inj L X Y ∧ Matches J K L := by
  obtain ⟨d,rfl⟩ := onto U J
  obtain ⟨e,rfl⟩ := onto U K
  let Q (V : Ultra A) (x y : Obj V) := ∃ i, Edge (obj V d) x i ∧ Edge (obj V e) y i
  have l (x y : Name A) : Local (fun V => Q V (obj V x) (obj V y)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun i => ((raw d).edge (raw x) (raw i)).and ((raw e).edge (raw y) (raw i))
  obtain ⟨L,s,g⟩ := Local.relation (Q := Q) l U X Y
  refine ⟨L,⟨⟨s,?_⟩,?_⟩,fun _ _ u => ((g ..).mp u).2.2⟩
  · intro x hx
    obtain ⟨i,_,ei⟩ := a.1.value hx
    obtain ⟨z,hz,ez⟩ := Arr.value f ((pair_iff U ..).mpr ⟨hx,hx⟩)
    obtain ⟨j,_,ej⟩ := a.1.value hz
    obtain ⟨u,_,_,_,eu,_,_⟩ := c i i j ⟨x,x,z,ez,ei,ei,ej⟩
    have hu := (b.1.bounds eu).1
    refine ⟨_,⟨hu,(g ..).mpr ⟨hx,hu,_,ei,eu⟩⟩,fun v hv => ?_⟩
    obtain ⟨k,ek,ev⟩ := ((g ..).mp hv.2).2.2
    rw [a.1.unique ek ei] at ev
    exact b.2 v hv.1 u hu i ev eu
  · intro x hx y hy z ex ey
    obtain ⟨i,ei,fi⟩ := ((g ..).mp ex).2.2
    obtain ⟨j,ej,fj⟩ := ((g ..).mp ey).2.2
    rw [b.1.unique fj fi] at ej
    exact a.2 x hx y hy i ei ej

def PreservesOp {V : Ultra A} (L F B : Obj V) :=
  ∀ x y z u v w, App F x y z → Edge L x u → Edge L y v → Edge L z w → App B u v w

theorem transfer_op {L : Obj U} (b : Inj K Y (reals U)) (m : Matches J K L)
    (c : Copies J F K B) : PreservesOp L F B := by
  intro x y z u v w h ex ey ez
  obtain ⟨i,ei,ui⟩ := m _ _ ex
  obtain ⟨j,ej,vj⟩ := m _ _ ey
  obtain ⟨k,ek,wk⟩ := m _ _ ez
  obtain ⟨a,d,e,r,ai,dj,el⟩ := c i j k ⟨x,y,z,h,ei,ej,ek⟩
  have uniq (x y i) (p : Edge K x i) (q : Edge K y i) :=
    b.2 x (b.1.bounds p).1 y (b.1.bounds q).1 i p q
  rw [uniq u a i ui ai,uniq v d j vj dj,uniq w e k wk el]
  exact r
end IU.Model1636.Extension
