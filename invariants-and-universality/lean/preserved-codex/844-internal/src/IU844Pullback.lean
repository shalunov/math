import IU844BoundRead
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c C B₀ D f g h U V X Y A B E s x y μ : M}
set_option maxHeartbeats 25000000
set_option maxRecDepth 6500

theorem FO.preimage (f : M) : Internal₂ (Preimage f) := by
  intro α x y hx hy
  unfold Preimage
  inside

theorem Preimage.unique (p : Preimage f A X) (q : Preimage f A Y)
    (zf : ZF M) : X = Y := zf.ext _ _ fun x => (p x).trans (q x).symm

theorem Preimage.mono (p : Preimage f A X) (q : Preimage f B Y)
    (h : Sub A B) : Sub X Y := by
  intro x hx
  obtain ⟨u,ua,xu⟩ := (p x).1 hx
  exact (q x).2 ⟨u,h _ ua,xu⟩

theorem Maps.pre_full (mf : Maps f c C) : Preimage f C c := by
  intro x
  refine ⟨fun xc => ?_,fun ⟨_,_,xu⟩ => mf.1.domain xu⟩
  obtain ⟨u,xu⟩ := mf.1.total xc
  exact ⟨u,mf.2 _ _ xc xu,xu⟩

theorem Preimage.iff_of_app (p : Preimage f A X) (mf : Maps f c C) (a : App f x y) :
    x ∈ᵐ X ↔ y ∈ᵐ A := by
  refine ⟨fun h => ?_,fun h => (p x).2 ⟨y,h,a⟩⟩
  obtain ⟨u,hu,xu⟩ := (p x).1 h
  exact mf.1.unique xu a ▸ hu

theorem Preimage.diff (p : Preimage f A X) (q : Preimage f B Y)
    (mf : Maps f c C) (h : Diff C A B) : Diff c X Y := by
  intro x
  by_cases xc : x ∈ᵐ c
  · obtain ⟨y,a⟩ := mf.1.total xc
    rw [p.iff_of_app mf a,q.iff_of_app mf a,h y]
    simp only [xc,mf.2 x y xc a,true_and]
  · exact iff_of_false (fun u => xc (mf.1.domain ((q x).1 u).choose_spec.2)) (fun u => xc u.1)

def Pulled (w f g h : M) : Prop :=
  Graph h w ∧ ∀ i A X, App g i A → App h i X → Preimage f A X

theorem ZF.pulled (zf : ZF M) (mf : Maps f c C) (mg : Graph g w) :
    ∃ h, Pulled w f g h := by
  let R := fun i X => ∃ A, App g i A ∧ Preimage f A X
  have dr : Internal₂ R := by
    intro α i X hi hx
    unfold R
    repeat' first | apply FO.preimage | in_step
  have total : ∀ i, i ∈ᵐ w → ∃! X, R i X := by
    intro i hi
    obtain ⟨A,ga⟩ := mg.total hi
    obtain ⟨X,p⟩ := zf.preimage mf.1 A
    refine ⟨X,⟨A,ga,p⟩,?_⟩
    rintro Y ⟨B,gb,q⟩
    obtain rfl := mg.unique ga gb
    exact q.unique p zf
  obtain ⟨h,gh,rep⟩ := zf.graphOf _ w dr total
  refine ⟨h,gh,?_⟩
  intro i A X ga hx
  obtain ⟨_,B,gb,p⟩ := (rep i X).1 hx
  obtain rfl := mg.unique ga gb
  exact p

theorem Pulled.union (p : Pulled w f g h) (mg : Graph g w)
    (u : SeqUnion w g U) (v : SeqUnion w h V) : Preimage f U V := by
  intro x
  rw [v x]
  constructor
  · rintro ⟨i,X,iw,hx,xx⟩
    obtain ⟨A,ga⟩ := mg.total iw
    obtain ⟨a,aa,xa⟩ := (p.2 i A X ga hx x).1 xx
    exact ⟨a,(u a).2 ⟨i,A,iw,ga,aa⟩,xa⟩
  · rintro ⟨y,yu,xy⟩
    obtain ⟨i,A,iw,ga,ya⟩ := (u y).1 yu
    obtain ⟨X,hx⟩ := p.1.total iw
    exact ⟨i,X,iw,hx,(p.2 i A X ga hx x).2 ⟨y,ya,xy⟩⟩

theorem Pulled.inc (p : Pulled w f g h) (mg : Graph g w) (ig : Increasing w g) :
    Increasing w h := by
  intro i j X Y ij jw hx hy
  obtain ⟨A,ga⟩ := mg.total (p.1.domain hx)
  obtain ⟨B,gb⟩ := mg.total jw
  exact (p.2 _ _ _ ga hx).mono (p.2 _ _ _ gb hy) (ig i j A B ij jw ga gb)


def LawMap (c C B₀ D f : M) : Prop :=
  Maps f c C ∧ ∀ A X, A ∈ᵐ D → Preimage f A X → X ∈ᵐ B₀

def GeneratedBy (w C D : M) (Op : M → Prop) : Prop :=
  SigmaAlgebra w C D ∧ (∀ U, Op U → U ∈ᵐ D) ∧
    ∀ E, SigmaAlgebra w C E → (∀ U, Op U → U ∈ᵐ E) → Sub D E

theorem LawMap.of_open {Op : M → Prop} (zf : ZF M)
    (src : SigmaAlgebra w c B₀) (bor : GeneratedBy w C D Op) (mf : Maps f c C)
    (op : ∀ A X, Op A → Preimage f A X → X ∈ᵐ B₀) : LawMap c C B₀ D f := by
  obtain ⟨E,hE⟩ := zf.sep (fun A => ∀ X, Preimage f A X → X ∈ᵐ B₀) D
    (by repeat' first | apply FO.preimage | in_step)
  have sig := bor.1
  have se : SigmaAlgebra w C E := by
    refine ⟨(hE C).2 ⟨sig.1,fun _ p => (mf.pre_full.unique p zf) ▸ src.1⟩,
      fun A ha => sig.2.1 A ((hE A).1 ha).1,?_,?_⟩
    · intro A ha
      obtain ⟨ad,s⟩ := (hE A).1 ha
      obtain ⟨B,hb,bd⟩ := sig.2.2.1 A ad
      obtain ⟨X,px⟩ := zf.preimage mf.1 A
      obtain ⟨Y,hy,yd⟩ := src.2.2.1 X (s X px)
      refine ⟨B,hb,(hE B).2 ⟨bd,?_⟩⟩
      intro Z pz
      exact zf.ext Y Z (fun x => (hy x).trans ((px.diff pz mf hb) x).symm) ▸ yd
    · intro g mg
      obtain ⟨U,gu,ud⟩ := sig.2.2.2 g (mg.widen (fun A ha => ((hE A).1 ha).1))
      obtain ⟨h,ph⟩ := zf.pulled mf mg.1
      have mh : Maps h w B₀ := by
        refine ⟨ph.1,?_⟩
        intro i X iw hx
        obtain ⟨A,ga⟩ := mg.1.total iw
        exact ((hE A).1 (mg.2 i A iw ga)).2 X (ph.2 i A X ga hx)
      obtain ⟨V,hv,vd⟩ := src.2.2.2 h mh
      exact ⟨U,gu,(hE U).2 ⟨ud,fun _ px => (ph.union mg.1 gu hv).unique px zf ▸ vd⟩⟩
  have inc := bor.2.2 E se (fun A ha => (hE A).2 ⟨bor.2.1 A ha,fun X => op A X ha⟩)
  exact ⟨mf,fun A X ad => ((hE A).1 (inc A ad)).2 X⟩

def BorelMap (c D f : M) : Prop := LawMap c c D D f

theorem BorelMap.of_open (zf : ZF M) (bor : Borel w c D) (mf : Maps f c c)
    (op : ∀ A X, OpenSet w c A → Preimage f A X → X ∈ᵐ D) : BorelMap c D f :=
  LawMap.of_open (Op := OpenSet w c) zf bor.1 bor mf op

end IU844
