import SharpMarkedGreatestInsert
import SharpOriginalOrdinals
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

def sharpBadCertRow (V : ZFCModel.{0}) (m P U c K rank : V.obj) : Prop :=
  ∃ p a b ra rb t, V.mem p P ∧ V.mem a U ∧ V.mem b U ∧
    V.atPair rank a ra ∧ V.atPair rank b rb ∧
    (V.mem ra m ∨ ra = m) ∧ (V.mem rb m ∨ rb = m) ∧
    t = V.ordered a b ∧ V.atPair c p t ∧ ¬ V.atPair K p t

theorem sharp_bad_cert_row_def (V : ZFCModel.{0}) :
    V.D (fun s => sharpBadCertRow V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  unfold sharpBadCertRow
  repeat apply D.some
  exact (D.atom V 5 7).both ((D.atom V 4 8).both ((D.atom V 3 8).both
    ((D.atPair V 11 4 2).both ((D.atPair V 11 3 1).both
      (((D.atom V 2 6).either (D.equal V 2 6)).both (((D.atom V 1 6).either (D.equal V 1 6)).both
        ((D.orderedEq V 0 4 3).both ((D.atPair V 9 5 0).both (D.atPair V 10 5 0).neg))))))))

theorem sharp_marked_name_child_rank {U k bank p a x : V.obj} (trans : V.isTrans U)
    (down : ∀ x y, V.mem y U → V.mem x U → V.mem x y → V.mem (V.app bank x) (V.app bank y))
    (ok : V.Ordinal k) (bm : V.Map bank U k) (xx : V.mem x U)
    (ent : IU11121.Forcing.Entry O p a x) :
    V.mem a U ∧ V.mem (V.app bank a) (V.app bank x) := by
  obtain ⟨t,_,e⟩ := ent
  have oU := trans _ xx _ e
  have pairMem : V.mem (V.pair a t) (V.ordered a t) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  have pairU := trans _ oU _ pairMem
  have aPair : V.mem a (V.pair a t) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have aU := trans _ pairU _ aPair
  have oa := ord_mem ok (bm.2 _ xx).1
  have r1 := down _ _ pairU aU aPair
  have r2 := down _ _ oU pairU pairMem
  have r3 := down _ _ xx oU e
  have ordO := ord_mem ok (bm.2 _ oU).1
  exact ⟨aU,oa.1 _ r3 _ (ordO.1 _ r2 _ r1)⟩

theorem sharp_bad_row_bound {U k p a b c K bank : V.obj} (M : Presentation O)
    (ok : V.Ordinal k) (bm : V.Map bank U k)
    (au : V.mem a U) (bu : V.mem b U) (hc : Triples O c p a b) (bad : ¬ V.atPair K p (V.ordered a b)) :
    ∃ m, V.mem m k ∧ sharpBadCertRow V m M.carrier U c K bank ∧
      (m = V.app bank a ∨ m = V.app bank b) := by
  have ar := bm.2 _ au
  have br := bm.2 _ bu
  rcases sharp_ordinal_trichotomy (ord_mem ok ar.1) (ord_mem ok br.1) with e|e|e
  · exact ⟨_,ar.1,⟨p,a,b,_,_,_,(M.valid p).mpr hc.1,au,bu,ar.2,br.2,
      .inr rfl,.inr e.symm,rfl,hc.2,bad⟩,.inl rfl⟩
  · exact ⟨_,br.1,⟨p,a,b,_,_,_,(M.valid p).mpr hc.1,au,bu,ar.2,br.2,
      .inl e,.inr rfl,rfl,hc.2,bad⟩,.inr rfl⟩
  · exact ⟨_,ar.1,⟨p,a,b,_,_,_,(M.valid p).mpr hc.1,au,bu,ar.2,br.2,
      .inr rfl,.inl e,rfl,hc.2,bad⟩,.inl rfl⟩
end IU13B2.Dyadic.InternalTree.Loom
