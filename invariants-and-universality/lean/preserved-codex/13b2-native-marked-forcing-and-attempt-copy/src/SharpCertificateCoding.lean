import SharpCertificateCompose
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_ambient_product (V : ZFCModel.{0}) (A B : V.obj) :
    ∃ X, V.Product A B X := by
  let U := V.sUnion (V.pair A B)
  let Q := V.power (V.power U)
  obtain ⟨X,hx⟩ := V.cut Q (push A (V.env B))
    (fun s => ∃ a b, V.mem a (s 1) ∧ V.mem b (s 2) ∧ s 0 = V.ordered a b)
    (D.some (D.some ((D.atom V 1 3).both ((D.atom V 0 4).both (D.orderedEq V 2 1 0)))))
  refine ⟨X,fun z => ?_⟩
  constructor
  · intro h
    exact ((hx z).mp h).2
  · rintro ⟨a,b,aA,bB,rfl⟩
    have aU : V.mem a U := (V.laws.union_spec _ _).mpr ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),aA⟩
    have bU : V.mem b U := (V.laws.union_spec _ _).mpr ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),bB⟩
    have zQ : V.mem (V.ordered a b) Q := (V.laws.power_spec _ _).mpr (fun x hx' => by
      rcases (V.laws.pair_spec _ _ _).mp hx' with rfl|rfl
      · exact (V.laws.power_spec _ _).mpr (fun y hy =>
          (((V.laws.pair_spec _ _ _).mp hy).elim id id).symm ▸ aU)
      · exact (V.laws.power_spec _ _).mpr (fun y hy =>
          ((V.laws.pair_spec _ _ _).mp hy).elim (fun e => e.symm ▸ aU) (fun e => e.symm ▸ bU)))
    exact (hx _).mpr ⟨zQ,a,b,aA,bB,rfl⟩

def sharpCodedRaw (V : ZFCModel.{0}) (L c p x y : V.obj) : Prop :=
  ∃ q t, V.atPair L p q ∧
    ((t = V.ordered x y ∧ V.atPair c q t) ∨ (t = V.ordered y x ∧ V.atPair c q t))

theorem sharp_coded_raw_def (V : ZFCModel.{0}) (L c p x y : Nat) :
    V.D (fun s => sharpCodedRaw V (s L) (s c) (s p) (s x) (s y)) := by
  unfold sharpCodedRaw
  apply D.some
  apply D.some
  exact (D.atPair V (L+2) (p+2) 1).both
    (((D.orderedEq V 0 (x+2) (y+2)).both (D.atPair V (c+2) 1 0)).either
      ((D.orderedEq V 0 (y+2) (x+2)).both (D.atPair V (c+2) 1 0)))

theorem sharp_coded_raw_read (M : Presentation O) {c U p x y : V.obj}
    (xu : V.mem x U) (yu : V.mem y U) :
    sharpCodedRaw V M.edges c p x y ↔
      sharpRefinementClosure O (sharpLocalRelation U (Triples O c)) p x y := by
  constructor
  · rintro ⟨q,t,h,raw⟩
    have refn := (M.edge p q).mp h
    refine ⟨q,refn,?_⟩
    exact raw.elim (fun ⟨e,ed⟩ => .inl ⟨xu,yu,refn.2.1,e ▸ ed⟩)
      (fun ⟨e,ed⟩ => .inr ⟨yu,xu,refn.2.1,e ▸ ed⟩)
  · rintro ⟨q,refn,h⟩
    rcases h with h|h
    · exact ⟨q,_,(M.edge p q).mpr refn,.inl ⟨rfl,h.2.2.2⟩⟩
    · exact ⟨q,_,(M.edge p q).mpr refn,.inr ⟨rfl,h.2.2.2⟩⟩

theorem sharp_reify_compose_certificate (M : Presentation O) {c U : V.obj}
    (hc : Certificate O c) (ut : V.isTrans U) :
    ∃ d, Certificate O d ∧ ∀ p x z, Triples O d p x z ↔
      sharpComposeClosure O (sharpLocalRelation U (Triples O c)) p x z := by
  obtain ⟨J,pairs⟩ := sharp_ambient_product V U U
  let f (p t : V.obj) := ∃ x y z, V.mem x U ∧ V.mem y U ∧ V.mem z U ∧
    t = V.ordered x z ∧ sharpCodedRaw V M.edges c p x y ∧ sharpCodedRaw V M.edges c p y z
  obtain ⟨d,rd⟩ := V.relate M.carrier J (push U (push M.edges (V.env c)))
    (fun s => ∃ x y z, V.mem x (s 2) ∧ V.mem y (s 2) ∧ V.mem z (s 2) ∧
      s 1 = V.ordered x z ∧ sharpCodedRaw V (s 3) (s 4) (s 0) x y ∧
      sharpCodedRaw V (s 3) (s 4) (s 0) y z)
    (by
      apply D.some; apply D.some; apply D.some
      exact (D.atom V 2 8).both ((D.atom V 1 8).both ((D.atom V 0 8).both
        ((D.orderedEq V 4 2 0).both ((sharp_coded_raw_def V 9 10 3 2 1).both
          (sharp_coded_raw_def V 9 10 3 1 0))))))
  change V.Rel M.carrier J d f at rd
  have read (p x z : V.obj) : Triples O d p x z ↔
      sharpComposeClosure O (sharpLocalRelation U (Triples O c)) p x z := by
    constructor
    · intro h
      obtain ⟨p',t',pp,jj,eq'⟩ := rd.1 _ h.2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
      obtain ⟨x',y,z',xu,yu,zu,eq,xy,yz⟩ := (rd.2 _ _ pp jj).mp h.2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨y,(sharp_coded_raw_read M xu yu).mp xy,(sharp_coded_raw_read M yu zu).mp yz⟩
    · rintro ⟨y,xy,yz⟩
      obtain ⟨q,pq,hq⟩ := xy
      have xu : V.mem x U := hq.elim And.left (fun h => h.2.1)
      have yu : V.mem y U := hq.elim (fun h => h.2.1) And.left
      obtain ⟨r,pr,hr⟩ := yz
      have zu : V.mem z U := hr.elim (fun h => h.2.1) And.left
      exact ⟨pq.1,(rd.2 _ _ ((M.valid p).mpr pq.1) ((pairs _).mpr ⟨x,z,xu,zu,rfl⟩)).mpr
        ⟨x,y,z,xu,yu,zu,rfl,
          (sharp_coded_raw_read M xu yu).mpr ⟨q,pq,hq⟩,(sharp_coded_raw_read M yu zu).mpr ⟨r,pr,hr⟩⟩⟩
  refine ⟨d,?_,read⟩
  intro p x z t
  have h := sharp_compose_closure_postfixed (sharp_actual_certificate_localizes hc ut) p x z ((read _ _ _).mp t)
  exact ⟨fun q a r e => by obtain ⟨s,b,sr,eb,ab⟩ := h.1 q a r e; exact ⟨s,b,sr,eb,(read _ _ _).mpr ab⟩,
    fun q a r e => by obtain ⟨s,b,sr,eb,ab⟩ := h.2 q a r e; exact ⟨s,b,sr,eb,(read _ _ _).mpr ab⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
