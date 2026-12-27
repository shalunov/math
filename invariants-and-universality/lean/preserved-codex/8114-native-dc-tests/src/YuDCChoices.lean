import IU8111DC

/-! Internal sequences of arbitrary real approximation codes in ZF + DC.
Every state is a finite function, every transition extends that function. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

variable {P : N M → Real M → Prop}

def PartialChoices (P : N M → Real M → Prop) (n : N M) (F : M.obj) :=
  (∀ z, M.mem z F ↔ ∃ i : N M, i < n ∧ z = M.ordered i.v (read M F i.v)) ∧
  ∀ i : N M, i < n → ∃ r : Real M, read M F i.v = r.v ∧ P i r

def Node (P : N M → Real M → Prop) (z : M.obj) :=
  ∃ n : N M, ∃ F, z = M.ordered n.v F ∧ PartialChoices P n F

def ExtendsAt (M : Model.{u}) (z : M.obj) :=
  ∃ n : N M, ∃ F G, z = M.ordered (M.ordered n.v F) (M.ordered (S n).v G) ∧
    ∀ j : N M, j < n → read M F j.v = read M G j.v

theorem partialD (d : ChoiceDef M P) (a : Num A i) (b : V A f) :
    D A (fun z => PartialChoices P (i z) (f z)) := by
  apply D.and
  · fd
  apply D.allN
  let j := Num.norm (V.last A)
  apply D.imp (j.lt a.up)
  apply D.exR
  let r := RV.view (V.last A.up)
  exact (((b.up.rd j.v).up.eq r.v).and (d j.up r))

theorem nodeSet (d : ChoiceDef M P) : ∃ X, ∀ z, M.mem z X ↔ Node P z := by
  let T := M.sUnion (M.pair M.omega (M.power M.omega))
  let B := M.power (M.power T)
  let U := M.sUnion (M.pair M.omega (M.power B))
  have spec : D (base M) (Node P) := by
    apply D.exN
    apply D.ex
    let i := (Num.norm (V.last (base M))).up
    let b := V.last (base M).up
    exact ((V.root M).up.up.eq (i.v.ord b)).and (partialD d i b)
  obtain ⟨X,s⟩ := sep (M.power (M.power U)) spec
  refine ⟨X,fun z => (s z).trans ⟨And.right,fun q => ⟨?_,q⟩⟩⟩
  obtain ⟨n,F,rfl,p,r⟩ := q
  apply pair_bound
  · exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),n.ok⟩
  refine (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
    (M.power_spec _ _).mpr ?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (p z).mp hz
  obtain ⟨a,e,_⟩ := r i hi
  rw [e]
  exact pair_bound ((M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),i.ok⟩) ((M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.power_spec _ _).mpr a.sub⟩)

theorem appendChoice {n : N M} {F : M.obj} {r : Real M}
    (p : PartialChoices P n F) (u : P n r) :
    ∃ G, PartialChoices P (S n) G ∧ ∀ i : N M, i < n → read M F i.v = read M G i.v := by
  let t := M.ordered n.v r.v
  let G := M.sUnion (M.pair F (M.pair t t))
  have v (z) : M.mem z G ↔ M.mem z F ∨ z = t := by
    rw [show G = _ from rfl,M.union_spec]
    constructor
    · rintro ⟨a,b,h⟩
      rcases (M.pair_spec _ _ _).mp b with rfl|rfl
      · exact .inl h
      exact .inr (Or.elim ((M.pair_spec _ _ _).mp h) id id)
    · rintro (h|rfl)
      · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
      exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  have earlier (i : N M) (h : i < n) : read M F i.v = read M G i.v := by
    symm
    apply pick_spec (p:=M.atPair G i.v) ((v _).mpr (.inl ((p.1 _).mpr ⟨i,h,rfl⟩)))
    intro a ha
    rcases (v _).mp ha with e|e
    · obtain ⟨j,_,e⟩ := (p.1 _).mp e
      obtain ⟨k,b⟩ := op_inj (M:=M) e
      rwa [k]
    exact (ne_of_lt h (N.ext (op_inj (M:=M) e).1)).elim
  have last : read M G n.v = r.v := by
    apply pick_spec (p:=M.atPair G n.v) ((v _).mpr (.inr rfl))
    intro a ha
    rcases (v _).mp ha with e|e
    · obtain ⟨j,h,e⟩ := (p.1 _).mp e
      exact (ne_of_lt h (N.ext (op_inj (M:=M) e).1.symm)).elim
    exact (op_inj (M:=M) e).2
  refine ⟨G,⟨fun z => ?_,?_⟩,earlier⟩
  · rw [v,p.1]
    constructor
    · rintro (⟨i,h,rfl⟩|rfl)
      · exact ⟨i,ltS.mpr (.inr h),by rw [earlier i h]⟩
      exact ⟨n,next n,by rw [last]⟩
    rintro ⟨i,h,rfl⟩
    rcases ltS.mp h with rfl|hi
    · exact .inr (by rw [last])
    exact .inl ⟨i,hi,by rw [earlier i hi]⟩
  intro i hi
  rcases ltS.mp hi with rfl|e
  · exact ⟨r,last,u⟩
  rw [← earlier i e]
  exact p.2 _ e

def RealChoices (P : N M → Real M → Prop) (H : M.obj) :=
  (∀ z, M.mem z H ↔ ∃ i : N M, z = M.ordered i.v (read M H i.v)) ∧
  ∀ i : N M, ∃ r : Real M, read M H i.v = r.v ∧ P i r

theorem finite_choice_chain (dc : DC M) (d : ChoiceDef M P)
    (all : ∀ i, ∃ r, P i r) :
    ∃ G H : M.obj, RealChoices P H ∧
      (∀ n : N M, ∃ F, read M G n.v = M.ordered n.v F ∧ PartialChoices P n F) ∧
      ∀ n : N M, ∃ F K, read M G n.v = M.ordered n.v F ∧
        read M G (S n).v = M.ordered (S n).v K ∧ read M H n.v = read M K n.v ∧
        ∀ i : N M, i < n → read M F i.v = read M K i.v := by
  obtain ⟨X,xs⟩ := nodeSet d
  obtain ⟨R,rs⟩ := sep (M.power (M.power X)) (p:=ExtendsAt M) (by unfold ExtendsAt; fd)
  have totalR : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.atPair R x y := by
    intro x hx
    obtain ⟨n,F,rfl,p⟩ := (xs _).mp hx
    obtain ⟨r,v⟩ := all n
    obtain ⟨K,h,g⟩ := appendChoice p v
    have a := (xs _).mpr ⟨_,_,rfl,h⟩
    exact ⟨_,a,(rs _).mpr ⟨pair_bound hx a,n,F,K,rfl,g⟩⟩
  have empty : PartialChoices P 0 M.empty := by
    refine ⟨fun z => ⟨fun h => (M.empty_spec z h).elim,?_⟩,fun i h => (lt0 i h).elim⟩
    rintro ⟨j,h,_⟩
    exact (lt0 j h).elim
  obtain ⟨G,hG,h0,step⟩ := dc X R totalR _ ((xs _).mpr ⟨_,_,rfl,empty⟩)
  let state := fun n : N M => read M G n.v
  have number (n : N M) : ∃ F, state n = M.ordered n.v F := by
    apply D.ind (r:=fun i => ∃ F, state i = M.ordered i.v F) _ ⟨_,h0⟩ _ n
    · unfold state; fd
    rintro i ⟨F,e⟩
    obtain ⟨j,L,K,b,_⟩ := ((rs _).mp (step i)).2
    obtain ⟨u,v⟩ := op_inj (M:=M) b
    have eq := N.ext (op_inj (M:=M) (e.symm.trans u)).1
    exact ⟨K,by rw [← eq] at v; exact v⟩
  have partials (n : N M) : ∃ F, state n = M.ordered n.v F ∧ PartialChoices P n F := by
    obtain ⟨j,F,e,h⟩ := (xs _).mp (hG.2 n)
    obtain ⟨K,u⟩ := number n
    have w := N.ext (op_inj (M:=M) (u.symm.trans e)).1
    subst j
    exact ⟨F,e,h⟩
  let atN (i : N M) := pick M.empty fun F => state (S i) = M.ordered (S i).v F
  have de : V (base M) (fun z => atN (asN M z)) := by
    apply V.pick (r:=fun z F => state (S (asN M z)) = M.ordered (S (asN M z)).v F) (V.const _)
    unfold state; fd
  obtain ⟨H,spec⟩ := replace M.omega ((V.root _).ord (de.rd (V.root _)))
  have eq (i : N M) : read M H i.v = read M (atN i) i.v := by
    apply pick_spec (p:=M.atPair H i.v) ((spec _).mpr ⟨_,i.ok,by rw [asN_v]⟩)
    intro y hy
    obtain ⟨z,_,e⟩ := (spec _).mp hy
    obtain ⟨rfl,b⟩ := op_inj (M:=M) e
    rwa [asN_v] at b
  have get (i : N M) (F) (b : state (S i) = M.ordered (S i).v F) : atN i = F :=
    pick_spec (p:=fun k => state (S i) = M.ordered (S i).v k) b
      (fun _ h => (op_inj (M:=M) (h.symm.trans b)).2)
  refine ⟨G,H,⟨fun z => ?_,fun i => ?_⟩,partials,fun n => ?_⟩
  · rw [spec]
    constructor
    · rintro ⟨a,ha,e⟩
      let i : N M := ⟨a,ha⟩
      refine ⟨i,?_⟩
      rw [eq]
      rw [show asN M a = i from asN_v i] at e
      exact e
    rintro ⟨i,rfl⟩
    exact ⟨_,i.ok,by rw [asN_v,eq]⟩
  · obtain ⟨F,b,p⟩ := partials (S i)
    rw [eq,get i F b]
    exact p.2 i (next i)
  obtain ⟨F,b⟩ := number n
  obtain ⟨j,L,K,c,p⟩ := ((rs _).mp (step n)).2
  obtain ⟨u,v⟩ := op_inj (M:=M) c
  have w := N.ext (op_inj (M:=M) (b.symm.trans u)).1
  subst j
  exact ⟨L,K,u,v,by rw [eq,get n K v],p⟩

end IU8114
