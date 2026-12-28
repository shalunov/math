import IU11121RowsFixedCount
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem cut_pass_link (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (link : LocalLink V T r B C)
    (pass : CutPass V κ Φ N p r C a b e l) : CutPass V κ Φ N p r B a b e l := by
  obtain ⟨q,U,tr,ref,near,att,avoid⟩ := pass
  exact ⟨q,U,tr,ref,near,att,fun x j mx nx ml h =>
    avoid x j mx nx ml (link _ (refined_domain tree tr ref _ mx) (tr.2.2 _ mx).1 h)⟩

theorem graph_correction (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {k a : Iℕ V} (nd : Node V.toSets .star N r k.val)
    (ob : GraphObstructions V N T a.val h L X Y B)
    (mx : V.mem x X) (my : V.mem y Y) (mz : V.mem z Y)
    (eq : FixOutput V r k.val a.val x y z) :
    LocalLink V T r (V.app (V.app B V.empty) (V.ordered x z))
      (V.app (V.app B k.val) (V.ordered x y)) := by
  intro s ms rs bad
  refine (ob _ _ _ _ k.num mx my).mpr ⟨ms,?_⟩
  rcases ((ob _ _ _ _ V.laws.infinity.1.1 mx mz).mp bad).2 with fail|⟨i,w,mi,_,sw,ne⟩
  · exact .inl fail
  let j : Iℕ V := ⟨i,V.omega_ord.1 _ a.num _ mi⟩
  rcases lt_or_ge j k with low|high
  · have ik : V.mem i k.val := ProductSpace.N.lt.mp low
    obtain ⟨_,mr⟩ := nd.2.1
    obtain ⟨_,_,⟨_,mt⟩,_⟩ := labelled tree ms
    have e := (map_at mt sw).symm.trans (map_at mt (rs _ (mr.2 _ ik).2))
    rw [e] at ne
    exact (ne (eq.1 _ ik).symm).elim
  have no : ¬V.mem i k.val := fun m => high.not_gt (ProductSpace.N.lt.mpr m)
  exact .inr ⟨i,w,mi,ProductSpace.N.sub.mp high,sw,fun d => ne (d.trans (eq.2 _ mi no).symm)⟩

def AllCuts (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p r B : V.obj) :=
  ∀ l, V.mem l V.omega → CutPass V κ Φ N p r B (1:Iℕ V).val (16:Iℕ V).val V.one l

theorem graph_many (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {a k h : Iℕ V} (nd : Node V.toSets .star N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V .star N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (box : DigitBox V N a.val e f X) (ek : V.sub e k.val)
    (ka : k ≤ a) (ah : a ≤ h) (sp : Space V a.val Y) (pr : V.Product X Y J)
    (labels : HalfLabels V .star N T h.val X L)
    (ob : GraphObstructions V N T a.val h.val L X Y B) :
    ∃ H, V.sub H J ∧ number V J ≤ 8 * (number V H * internalExp 2 k) ∧
      ∀ j, V.mem j H → AllCuts V .star Φ N p r (V.app (V.app B V.empty) j) := by
  have sub := ProductSpace.N.sub.mp ka
  have sys := graph_system std sc tree nd box (join_sub (V:=V) ek sub) ek ah sp pr labels ob
  obtain ⟨G,gj,ge,pass⟩ := many_survive std sc tree nd (ka.trans ah) large norm mass sys
  obtain ⟨H,hj,cover,back⟩ := corrected_pairs std nd box sp sub pr G
  have size := corrected_count std (k:=k) sub pr sp gj hj sys.1 cover
  refine ⟨H,hj,ge.trans (mul_le_mul_of_nonneg_left size (ProductSpace.N.nonneg _)),?_⟩
  intro j mj l ml
  obtain ⟨x,z,mx,mz,rfl⟩ := (pr _).mp (hj _ mj)
  obtain ⟨y,xy,fix⟩ := back _ _ mj
  have my := (split_member pr (gj _ xy)).2
  exact cut_pass_link tree (graph_correction tree nd ob mx my mz fix) (pass _ xy _ ml)

end
end IU11121.Spectra.FreshRows
