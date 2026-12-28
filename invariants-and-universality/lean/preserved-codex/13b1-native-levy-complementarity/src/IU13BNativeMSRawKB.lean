import IU13BNativeMSKBTree
import IU13BNativeRawConstrainedWords

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def DefWordAgree (M : ZFCModel.{0}) (i a b : M.obj) :=
  ∀ d u v, M.mem d i → M.atPair a d u → M.atPair b d v → u = v

def DefKB (M : ZFCModel.{0}) (ω a b : M.obj) :=
  ∃ i j, M.mem i ω ∧ M.mem j ω ∧ SupportMap M a i ω ∧ SupportMap M b j ω ∧
    ((M.mem j i ∧ DefWordAgree M j a b) ∨
    ∃ d, M.mem d i ∧ M.mem d j ∧ DefWordAgree M d a b ∧
      ∃ u v, M.atPair a d u ∧ M.atPair b d v ∧ M.mem u v)

theorem def_kb_iff {a b : M.obj} : DefKB M M.omega a b ↔ KBLtWord M a b := by
  have same i j (ma : M.Map a i M.omega) (mb : M.Map b j M.omega)
      {d : M.obj} (da : M.sub d i) (db : M.sub d j) :
      DefWordAgree M d a b ↔ WordAgree M d a b := by
    constructor
    · intro h u ud
      exact h _ _ _ ud (ma.2 _ (da _ ud)).2 (mb.2 _ (db _ ud)).2
    · intro h u x y ud ax by'
      rw [←map_at ma ax,←map_at mb by']
      exact h _ ud
  constructor
  · rintro ⟨i,j,iw,jw,sa,sb,h⟩
    have ma := supportMap_iff.mp sa
    have mb := supportMap_iff.mp sb
    refine ⟨i,j,iw,jw,ma,mb,?_⟩
    rcases h with ⟨ji,p⟩|⟨d,di,dj,p,u,v,au,bv,uv⟩
    · exact .inl ⟨ji,(same _ _ ma mb (M.omega_ord.2.1 _ iw _ ji) (fun _ h => h)).mp p⟩
    · exact .inr ⟨d,di,dj,(same _ _ ma mb (M.omega_ord.2.1 _ iw _ di)
        (M.omega_ord.2.1 _ jw _ dj)).mp p,
        by rw [map_at ma au,map_at mb bv]; exact uv⟩
  · rintro ⟨i,j,iw,jw,ma,mb,h⟩
    refine ⟨i,j,iw,jw,supportMap_iff.mpr ma,supportMap_iff.mpr mb,?_⟩
    rcases h with ⟨ji,p⟩|⟨d,di,dj,p,uv⟩
    · exact .inl ⟨ji,(same _ _ ma mb (M.omega_ord.2.1 _ iw _ ji) (fun _ h => h)).mpr p⟩
    · exact .inr ⟨d,di,dj,(same _ _ ma mb (M.omega_ord.2.1 _ iw _ di)
        (M.omega_ord.2.1 _ jw _ dj)).mpr p,_,_,(ma.2 _ di).2,(mb.2 _ dj).2,uv⟩

theorem kb_word_trans {a b c : M.obj} (ab : KBLtWord M a b) (bc : KBLtWord M b c) :
    KBLtWord M a c := by
  obtain ⟨i,j,iw,jw,am,bm,h⟩ := ab
  obtain ⟨j',k,j'w,kw,bm',cm,l⟩ := bc
  have eq := word_length_unique bm bm'
  subst j'
  exact ⟨i,k,iw,kw,am,cm,kb_trans iw jw kw M.omega_ord cm h l⟩

theorem kb_word_irrefl (a : M.obj) : ¬KBLtWord M a a := by
  rintro ⟨i,j,_,_,am,am',r⟩
  have eq := word_length_unique am am'
  subst j
  exact kb_self_false r

theorem raw_nor_kb_order {F π i q T m n u v b₀ Q : M.obj}
    (words : words M F) (node : PassingWords M F π i q T m n u v b₀ Q) :
    ∃ R, M.Rel Q Q R (KBLtWord M) ∧
      (∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a) ∧
      (∀ a b c, M.atPair R a b → M.atPair R b c → M.atPair R a c) ∧
      (∀ a b, M.mem a Q → M.mem b Q → M.sub b a → b ≠ a → M.atPair R a b) := by
  obtain ⟨R,r⟩ := M.relate Q Q (M.env M.omega)
    (fun s => DefKB M (s 2) (s 0) (s 1))
    (by unfold DefKB DefWordAgree SupportMap; sets16410)
  change M.Rel Q Q R (DefKB M M.omega) at r
  have rr : M.Rel Q Q R (KBLtWord M) :=
    ⟨r.1,fun a b ha hb => (r.2 _ _ ha hb).trans def_kb_iff⟩
  have dom {a b} (edge : M.atPair R a b) : M.mem a Q ∧ M.mem b Q := by
    obtain ⟨x,y,xq,yq,e⟩ := rr.1 _ edge
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨xq,yq⟩
  refine ⟨R,rr,?_,?_,?_⟩
  · intro a b aQ bQ
    obtain ⟨i,iw,am⟩ := (words a).mp ((node _).mp aQ).1
    obtain ⟨j,jw,bm⟩ := (words b).mp ((node _).mp bQ).1
    rcases kb_trichotomy iw jw am bm M.omega_ord with e|e|e
    · exact .inl e
    · exact .inr (.inl ((rr.2 _ _ aQ bQ).mpr ⟨i,j,iw,jw,am,bm,e⟩))
    · exact .inr (.inr ((rr.2 _ _ bQ aQ).mpr ⟨j,i,jw,iw,bm,am,e⟩))
  · intro a b c ab bc
    obtain ⟨aQ,bQ⟩ := dom ab
    obtain ⟨_,cQ⟩ := dom bc
    exact (rr.2 _ _ aQ cQ).mpr (kb_word_trans ((rr.2 _ _ aQ bQ).mp ab) ((rr.2 _ _ bQ cQ).mp bc))
  · intro a b aQ bQ sub ne
    obtain ⟨i,iw,am⟩ := (words a).mp ((node _).mp aQ).1
    obtain ⟨j,jw,bm⟩ := (words b).mp ((node _).mp bQ).1
    exact (rr.2 _ _ aQ bQ).mpr (kb_word_prefix iw jw am bm sub ne)

end IU13B1.Large
