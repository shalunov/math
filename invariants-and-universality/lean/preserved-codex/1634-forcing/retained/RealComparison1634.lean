import FaceBits1634

/-! The three endings are tested with the same notions on all reals.
In the graph-Cohen extension no single output bit of a universal
decoder can agree even locally with a named Fσ test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonBV IU1631 IU1632 IU1634.Borel IU.Model1636
variable {B : Type} [CompleteBooleanAlgebra B]

def oneBit (T : Borel.Test B) : B :=
  ⨆ W : {W : Name B // Name.sub W (IU1633.Names.space B (Fin 2)) = ⊤ ∧
    IU1633.Names.NamedFSigma (Fin 2) W},
      ⨅ x, ⨅ y, same (IU1633.Names.test W.val ![x,y]) (T x y)

def someFSigma (B : Type) [CompleteBooleanAlgebra B] : B :=
  ⨆ F : Borel.Decoder B, (⨅ n, oneBit (fun x y => F x y n)) ⊓ realUniversal F

theorem code_below {p a b c : B} (h : p ≤ same a b) (k : p ≤ same b c) : p ≤ same a c := by
  have e : p ⊓ a = p ⊓ c := (local_same h).trans (local_same k)
  exact le_inf (le_himp_iff.mpr (e.le.trans inf_le_right))
    (le_himp_iff.mpr (e.ge.trans inf_le_right))

theorem oneBit_borel (T : Borel.Test B) : oneBit T ≤ bitTest T := by
  refine iSup_le fun W => ?_
  let S : Borel.Test B := fun x y => IU1633.Names.test W.val ![x,y]
  have hS : bitTest S = ⊤ :=
    FSigmaCode.fsigma_borel _ ((IU1633.Names.fsigma_iff _ W.val).mpr W.property.2)
  let e := ⨅ x, ⨅ y, same (S x y) (T x y)
  change e ≤ _
  rw [← inf_top_eq e, ← hS, bitTest, inf_iSup_eq]
  refine iSup_le fun c => le_iSup_of_le c ?_
  rw [inf_iSup_eq]
  refine iSup_le fun v => le_iSup_of_le v (le_inf (inf_le_right.trans inf_le_left)
    (le_iInf fun x => le_iInf fun y => ?_))
  have hr := (((show e ⊓ c.reads v S ≤ c.reads v S from inf_le_right).trans
    inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ y)
  exact le_inf (code_below (hr.trans inf_le_left)
    ((inf_le_left.trans (iInf_le _ x)).trans (iInf_le _ y))) (hr.trans inf_le_right)

theorem sigma_borel (B : Type) [CompleteBooleanAlgebra B] : someFSigma B ≤ allBorel B :=
  iSup_mono fun _ => inf_le_inf_right _ (iInf_mono fun _ => oneBit_borel _)

theorem fsigma_top {F : Borel.Decoder B} (hf : namedBits F) (hu : realUniversal F = ⊤) :
    someFSigma B = ⊤ := by
  refine top_unique (le_iSup_of_le F (le_inf (le_iInf fun n => ?_) hu.ge))
  obtain ⟨W,hw,hs,he⟩ := hf n
  refine le_iSup_of_le ⟨W,hw,hs⟩ (le_iInf fun x => le_iInf fun y => ?_)
  change ⊤ ≤ same (IU1633.Names.test W ![x,y]) _
  rw [he]
  exact le_inf (le_himp_iff.mpr inf_le_right) (le_himp_iff.mpr inf_le_right)

theorem no_single_bit [Nontrivial B] (hc : Power B ℵ₀ K2)
    (hn : binaryBorelTruth K2 B = ⊥) (F : Borel.Decoder B) (n : ℕ) :
    realUniversal F ⊓ bitTest (fun x y => F x y n) = ⊥ ∧
    realUniversal F ⊓ oneBit (fun x y => F x y n) = ⊥ := by
  have h : realUniversal F ⊓ bitTest (fun x y => F x y n) ≤ ⊥ := by
    rw [← allRealsEquiv hc F, ← hn]
    exact le_iSup_of_le (fun x y => F x y n)
      (le_inf inf_le_right ((inf_le_left.trans inf_le_right).trans (covers_to_binary F n)))
  exact ⟨bot_unique h,bot_unique ((inf_le_inf_left _ (oneBit_borel _)).trans h)⟩

/-- Actual unary labels maximizing the Boolean supremum for a real
square. Choose a single partition for both functions and all arguments. -/
theorem square_max {F : Borel.Decoder B} (hu : realUniversal F = ⊤) : strongSquare F := by
  have hd : lawful ⊤ F := (lawful_iff _ _).mpr (hu.ge.trans inf_le_left)
  refine ⟨hd,fun A p ha => ?_⟩
  let U := RealName B → RealName B
  let works (z : U × U) := (unaryRespects z.1 ⊓ unaryRespects z.2) ⊓
    ⨅ x, ⨅ y, equal (F (z.1 x) (z.2 y)) (A x y)
  have h₀ : p ≤ ⨆ z, works z := by
    have hs := le_himp_iff.mp ((hu.ge.trans inf_le_right).trans (iInf_le _ A))
    exact (le_inf le_top ((lawful_iff _ _).mp ha)).trans
      (hs.trans (iSup_le fun f => iSup_le fun g => le_iSup works (f,g)))
  let idPair : U × U := (id,id)
  classical
  let val (z : U × U) := works z ⊔ if z = idPair then pᶜ else ⊥
  have tot : ⊤ ≤ ⨆ z, val z := by
    rw [← sup_compl_eq_top (x := p)]
    refine sup_le (h₀.trans (iSup_mono fun _ => le_sup_left)) (le_iSup_of_le idPair ?_)
    simp only [val,ite_true,le_sup_right]
  obtain ⟨a,h⟩ := Index.select val tot
  have atVal (z : U × U) : a.piece z ≤ val z := by simpa only [top_inf_eq] using h z
  let mix (e : U × U → U) (x : RealName B) := IU1633.Names.paste (fun z => e z x) a
  have atMix (e : U × U → U) (x : RealName B) (z : U × U) :
      a.piece z ≤ equal (mix e x) (e z x) := by
    refine le_iInf fun n => ?_
    have he := IU1633.Names.paste_at (fun t => e t x) a z le_rfl n
    exact le_inf (le_himp_iff.mpr (he.le.trans inf_le_right))
      (le_himp_iff.mpr (he.ge.trans inf_le_right))
  have loc (e : U × U → U) (hid : e idPair = id)
      (he : ∀ z, works z ≤ unaryRespects (e z)) : unary (mix e) := by
    intro x y
    rw [← inf_top_eq (equal x y),← a.total,inf_iSup_eq]
    refine iSup_le fun z => eq_trans (inf_le_right.trans (atMix e x z))
      (eq_trans ?_ (eq_rev (inf_le_right.trans (atMix e y z))))
    have he' : a.piece z ≤ unaryRespects (e z) := by
      refine (atVal z).trans (sup_le (he z) ?_)
      split
      · rename_i eq
        rw [eq,hid]
        exact le_iInf fun _ => le_iInf fun _ => le_himp_iff.mpr inf_le_right
      · exact bot_le
    exact (inf_comm _ _).le.trans (le_himp_iff.mp
      ((he'.trans (iInf_le _ x)).trans (iInf_le _ y)))
  refine ⟨mix Prod.fst,mix Prod.snd,loc _ rfl (fun _ => inf_le_left.trans inf_le_left),
    loc _ rfl (fun _ => inf_le_left.trans inf_le_right),fun x y => ?_⟩
  rw [← inf_top_eq p,← a.total,inf_iSup_eq]
  refine iSup_le fun z => eq_trans (hd _ _ _ _ _ le_top (inf_le_right.trans (atMix Prod.fst x z))
    (inf_le_right.trans (atMix Prod.snd y z))) ?_
  have hwork : p ⊓ a.piece z ≤ works z := by
    refine (inf_le_inf_left _ (atVal z)).trans ?_
    unfold val
    rw [inf_sup_left]
    refine sup_le inf_le_right ?_
    split <;> simp
  exact ((hwork.trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ y)

end IU1634.FaceRead
