import IU11121RowsTapeEndpoint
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
variable {R : V.obj} {side : Bool}

theorem tape_lower (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k l : Iℕ V} (nd : Node V.toSets κ N r k.val) (below : k ≤ l)
    (sp : Space V K Y) (fin : FiniteSet V K)
    (cut : TapeCut V κ N K l.val)
    (read : ∀ w, V.mem w E ↔ V.mem w Y ∧ TapeEnd V κ N p T l.val w)
    (att : Attains V κ N p T r α.val β.val l.val) :
    α * number V Y ≤ number V E * β := by
  have fy := finite_space fin sp
  have sub : V.sub E Y := fun _ m => ((read _).mp m).1
  have fe := fin_sub fy sub
  obtain ⟨f,fc⟩ := tape_counts std p T V.empty fe
  obtain ⟨g,gc⟩ := tape_counts std p T V.empty fy
  have hit : TapeSuccess V κ N p T V.empty l.val E := by
    intro w m s j ms ns h _
    obtain ⟨mw,endw⟩ := (read _).mp m
    exact ⟨V.laws.empty_spec _,endw.next std sc tree l.num ((sp _).mp mw) ms ns h⟩
  have ct : AmbientCount V κ N p T V.empty f g l.val := by
    refine ⟨fc.1,gc.1,?_,fun _ m => (fc.2 _ m).1,?_⟩
    · intro s ms
      obtain ⟨X,hx⟩ := tape_part std p T E s
      obtain ⟨Z,hz⟩ := tape_part std p T Y s
      rw [(fc.2 _ ms).2 (V.laws.empty_spec _) X hx,(gc.2 _ ms).2 (V.laws.empty_spec _) Z hz]
      exact number_mono (fin_sub fy (show V.sub Z Y from fun _ m => ((hz _).mp m).1))
        (fun _ m => (hz _).mpr ⟨sub _ ((hx _).mp m).1,((hx _).mp m).2⟩)
    intro s j n d P A F ms cell jl ch all
    exact ⟨tape_tally std sc tree (ord_mem V.omega_ord l.num) sp fe sub hit fc ms cell jl ch,
      fun _ m => tape_balance std sc tree sp fin (fun _ m => m)
        (fun _ _ a b _ => iff_of_true a b) gc ms cell (fun _ h => cut _ _ jl h) all ((ch _).mp m)⟩
  have last (s) (ms : V.mem s T) (ns : Node V.toSets κ N s l.val) :
      amountAt V g s = amountAt V f s := by
    obtain ⟨D,h⟩ := tape_part std p T Y s
    have t : TapePart V p T E s D := by
      intro w
      rw [h,read]
      exact ⟨fun ⟨m,b⟩ => ⟨⟨m,s,ms,ns,b⟩,b⟩, fun a => ⟨a.1.1,a.2⟩⟩
    rw [(gc.2 _ ms).2 (V.laws.empty_spec _) D h,(fc.2 _ ms).2 (V.laws.empty_spec _) D t]
  obtain ⟨u,b,tr,h⟩ := (attain_read tree.2.1).mp att
  have w := weight_induction std sc tree ct tr last below
  have lo := (supports_iff ct tr).mp w _ tree.2.1 nd
  have root (A : V.obj) : TapePart V p T A r A :=
    fun _ => (and_iff_left (tape_root tree _)).symm
  rw [(fc.2 _ tree.2.1).2 (V.laws.empty_spec _) E (root E),
    (gc.2 _ tree.2.1).2 (V.laws.empty_spec _) Y (root Y)] at lo
  have pb : 0 < number V b := by
    apply ProductSpace.N.pos.mpr
    rw [num_recover tr.2.1]
    exact tr.2.2.1
  apply cancel_pos_left _ pb
  calc
    _ = number V Y * (α * number V b) := by ring
    _ ≤ number V Y * (β * amountAt V u r) := mul_le_mul_of_nonneg_left h (ProductSpace.N.nonneg _)
    _ = β * (number V Y * amountAt V u r) := by ring
    _ ≤ β * (number V E * number V b) := mul_le_mul_of_nonneg_left lo (ProductSpace.N.nonneg _)
    _ = _ := by ring

end
end IU11121.Spectra.FreshRows
