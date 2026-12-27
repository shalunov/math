import DouchaFactorSplit16410
import FreeWordGroupEmbedding16410

/-! Build all four actual signed-word groups in a single model and
prove the base inclusion square literally commutes. This concerns
the specified alphabets, not arbitrary free amalgamation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5900000

namespace IU16410.DouchaMixed
open FreeWord
variable {M : ZFCModel.{0}}

structure SignedGroupChart (M : ZFCModel.{0}) (A : M.obj) where
  letters : M.obj
  opposite : M.obj
  group : GroupCode M
  domain : M.obj
  signed : Signed M A letters opposite
  word_iff : ∀ w, M.mem w group.carrier ↔ Code M letters M.omega opposite w
  product : ProductTable M letters group.carrier opposite domain group.mul
  identity : group.id = M.ordered M.empty M.empty

theorem signed_chart_exists (A : M.obj) : Nonempty (SignedGroupChart M A) := by
  obtain ⟨S,opp,G,D,signed,words,prod,e⟩ := signed_group_table A
  exact ⟨⟨S,opp,G,D,signed,words,prod,e⟩⟩

theorem signed_chart_inclusion {A B : M.obj} (G : SignedGroupChart M A) (H : SignedGroupChart M B)
    (sub : M.sub A B) :
    ∃ f, Embedding G.group H.group f ∧ ∀ x, M.mem x G.group.carrier → M.app f x = x :=
  signed_subalphabet_embedding G.signed H.signed sub G.word_iff H.word_iff
    G.product H.product G.identity H.identity

/-- Both factor embeddings land in one actual GroupCode and their
base images agree by literal signed-word readback. -/
theorem signed_inclusion_square {A C D E : M.obj}
    (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E) :
    ∃ (Base : SignedGroupChart M A) (L : SignedGroupChart M C)
      (R : SignedGroupChart M D) (U : SignedGroupChart M E) (f g p v : M.obj),
      Embedding Base.group L.group f ∧ Embedding Base.group R.group g ∧
      Embedding L.group U.group p ∧ Embedding R.group U.group v ∧
      CommonImage Base.group f g p v := by
  obtain ⟨Base⟩ := signed_chart_exists A
  obtain ⟨L⟩ := signed_chart_exists C
  obtain ⟨R⟩ := signed_chart_exists D
  obtain ⟨U⟩ := signed_chart_exists E
  obtain ⟨f,F,fId⟩ := signed_chart_inclusion Base L ac
  obtain ⟨g,G,gId⟩ := signed_chart_inclusion Base R ad
  obtain ⟨p,P,pId⟩ := signed_chart_inclusion L U ce
  obtain ⟨v,V,vId⟩ := signed_chart_inclusion R U de
  refine ⟨Base,L,R,U,f,g,p,v,F,G,P,V,fun c hc => ?_⟩
  have hl := (F.1.1.2 c hc).1
  have hr := (G.1.1.2 c hc).1
  exact (pId _ hl).trans ((fId _ hc).trans ((gId _ hc).symm.trans (vId _ hr).symm))

end IU16410.DouchaMixed
