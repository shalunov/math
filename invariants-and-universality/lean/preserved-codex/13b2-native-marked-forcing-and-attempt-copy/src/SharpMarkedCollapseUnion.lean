import SharpMarkedLocalCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

theorem sharp_marked_collect_collapse_union {A E G T P : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E)
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G) (pc : sharpLiteralConstructible V Par P) (pa : V.sub P A)
    (full : ∀ i, V.mem i P → ∃ F, sharpMarkedLocalCollapse V Par A E i F) :
    ∃ Q, sharpLiteralConstructible V Par Q ∧ ∀ z, V.mem z Q ↔
      ∃ j H a y, V.mem j P ∧ sharpMarkedHull V Par A E j H ∧
        V.mem a H ∧ z = V.ordered a y ∧ V.atPair G a y := by
  obtain ⟨Y,yc,ry⟩ := sharp_marked_collect_local_collapses ac ec gm onto trans edges pc pa full
  refine ⟨V.sUnion Y,sharp_marked_union yc,fun z => (V.laws.union_spec _ _).trans ?_⟩
  constructor
  · rintro ⟨F,fy,zf⟩
    obtain ⟨j,jp,fc,H,U,hh,uc,col⟩ := (ry _).mp fy
    obtain ⟨a,ah,rfl⟩ := col.1.1 _ zf
    have ag := sharp_collapse_roster_unique gm onto trans edges hh.2.1 col
    exact ⟨j,H,a,_,jp,hh,ah,rfl,(ag _ _ ah).mpr (col.1.2 _ ah).2⟩
  · rintro ⟨j,H,a,y,jp,hh,ah,rfl,ay⟩
    obtain ⟨F,w⟩ := full j jp
    have fY := (ry F).mpr ⟨j,jp,w⟩
    obtain ⟨_,H',U,h',_,col⟩ := w
    have eq := sharp_marked_hull_unique hh h'
    subst H'
    have ag := sharp_collapse_roster_unique gm onto trans edges hh.2.1 col
    exact ⟨F,fY,(ag _ _ ah).mp ay⟩

def sharpBRestrictedImage : SharpBoundedFormula :=
  .someMem 1 (sharpBAtPair 3 0 1)

theorem sharp_marked_restricted_range {P Q : V.obj}
    (pc : sharpLiteralConstructible V Par P) (qc : sharpLiteralConstructible V Par Q) :
    ∃ X, sharpLiteralConstructible V Par X ∧
      ∀ x, V.mem x X ↔ ∃ i, V.mem i P ∧ V.atPair Q i x := by
  let w := push P (V.env Q)
  let U := V.sUnion (V.sUnion Q)
  have uc := sharp_marked_union (sharp_marked_union qc)
  have wc (k : Nat) : sharpLiteralConstructible V Par (w k) := by
    cases k with | zero => exact pc | succ k => exact qc
  obtain ⟨X,xc,rx⟩ := sharp_marked_separation V Par U uc sharpBRestrictedImage.compile w (fun i _ => wc i)
  refine ⟨X,xc,fun x => ?_⟩
  have tr := sharp_literal_constructible_transitive V Par
  have ag (xu : V.mem x U) :=
    (sharpBRestrictedImage.absolute _ tr (push x w) (fun n => by
      cases n with | zero => exact tr _ _ uc xu | succ n => exact wc n))
  have eval : sharpBRestrictedImage.sat V (push x w) ↔ ∃ i, V.mem i P ∧ V.atPair Q i x := by
    unfold sharpBRestrictedImage
    simp only [SharpBoundedFormula.sat_someMem,sharp_bat_pair_sat,push]
    rfl
  rw [rx]
  constructor
  · exact fun ⟨xu,h⟩ => eval.mp ((ag xu).mp h)
  · rintro ⟨i,ip,ix⟩
    have mid : V.mem (V.pair i x) (V.sUnion Q) := (V.laws.union_spec _ _).mpr
      ⟨V.ordered i x,ix,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    have xu : V.mem x U := (V.laws.union_spec _ _).mpr
      ⟨_,mid,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact ⟨xu,(ag xu).mpr (eval.mpr ⟨i,ip,ix⟩)⟩

theorem sharp_marked_predecessor_collapse_step {A E G T i H F : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E)
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G)
    (h : sharpMarkedHull V Par A E i H) (fm : V.Map F H T) (ag : sharpAssignmentAgree V H G F)
    (prev : ∀ j, V.mem j A → V.atPair E j i → ∃ F, sharpMarkedLocalCollapse V Par A E j F) :
    sharpLiteralConstructible V Par F := by
  have iH := h.2.2.1
  have ia := h.2.1.1 _ iH
  obtain ⟨P,pc,rp⟩ := sharp_marked_predecessor_set ac ec ia
  have pa (j : V.obj) (jp : V.mem j P) := ((rp j).mp jp).1
  have pf (j : V.obj) (jp : V.mem j P) := prev _ (pa _ jp) ((rp _).mp jp).2
  obtain ⟨Q,qc,rq⟩ := sharp_marked_collect_collapse_union ac ec gm onto trans edges pc pa pf
  obtain ⟨Z,zc,rz⟩ := sharp_marked_restricted_range pc qc
  have ix : V.app G i = V.app F i := map_at gm ((ag _ _ iH).mpr (fm.2 _ iH).2)
  have eq : Z = V.app G i := V.laws.ext _ _ fun z => by
    rw [rz]
    constructor
    · rintro ⟨j,jp,jz⟩
      obtain ⟨_,_,a,y,_,_,_,p,q⟩ := (rq _).mp jz
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p
      exact map_at gm q ▸ (edges.2 _ _ (pa _ jp) ia).mp ((rp _).mp jp).2
    · intro zg
      obtain ⟨j,ja,jz⟩ := onto _ (trans _ (gm.2 _ ia).1 _ zg)
      have ji := (edges.2 _ _ ja ia).mpr (jz.symm ▸ zg)
      have jp := (rp _).mpr ⟨ja,ji⟩
      obtain ⟨H',hh⟩ := sharp_marked_hull_exists ac ec ja
      exact ⟨j,jp,(rq _).mpr ⟨j,H',j,z,jp,hh,hh.2.2.1,rfl,jz ▸ (gm.2 _ ja).2⟩⟩
  let last := V.ordered i (V.app F i)
  have lastC := sharp_marked_ordered (sharp_literal_constructible_transitive V Par _ _ ac ia)
    (ix ▸ eq ▸ zc)
  have ee : F = V.sUnion (V.pair Q (V.singleton last)) := V.laws.ext _ _ fun z => by
    rw [V.laws.union_spec]
    constructor
    · intro zF
      obtain ⟨j,jH,rfl⟩ := fm.1 _ zF
      rcases (sharp_marked_hull_decompose ac ec h j).mp jH with rfl|⟨k,J,ka,ki,hj,zJ⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · exact ⟨Q,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
          (rq _).mpr ⟨k,J,j,_,(rp _).mpr ⟨ka,ki⟩,hj,zJ,rfl,(ag _ _ jH).mpr (fm.2 _ jH).2⟩⟩
    · rintro ⟨Y,hY,hz⟩
      rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
      · obtain ⟨j,J,a,y,jp,hj,aj,rfl,ay⟩ := (rq _).mp hz
        have ah := (sharp_marked_hull_decompose ac ec h a).mpr
          (.inr ⟨j,J,pa _ jp,((rp _).mp jp).2,hj,aj⟩)
        exact (ag _ _ ah).mp ay
      · have eq := ((V.laws.pair_spec _ _ _).mp hz).elim id id
        exact eq.symm ▸ (fm.2 _ iH).2
  exact ee.symm ▸ sharp_marked_insert qc lastC

end IU13B2.Dyadic.InternalTree.Loom
