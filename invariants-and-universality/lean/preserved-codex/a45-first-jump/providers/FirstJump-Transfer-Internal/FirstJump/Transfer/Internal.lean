import FirstJump.Transfer.Internal.Endpoint
import FirstJump.Transfer.Internal.Tests

/-! Internal form of the first-jump transfer lemma. The source CommonTest,
target RandomMinimum, two oracle enumerations, and budget are the published
model types and the exact private Minima provider types. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical FirstJump.Minima.Internal
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
variable {y v m : Real M}

/-- Any internal random with a rational left name can serve as the new target. -/
theorem transfer_rational (d : TLe y v) (h : CommonTest y v)
    (r : MartinLof y m) (a : RationalLeftCE y m) :
    ∃ V W, UniformOpen v V ∧ UniformOpen (jump y) W ∧ Budget W ∧
      ∀ n, OpenAt V n m ∧ ∀ t, OpenAt V n t → OpenAt W n t := by
  obtain ⟨z,t,g,V,W,p,q,w,c⟩ := h
  obtain ⟨_,u,ha⟩ := rational_name a r
  obtain ⟨_,l,hb⟩ := rational_name g t
  exact transfer_names d t u l ha hb (V:=V) (W:=W) p q (fun j => (c j).1)
    (fun j => (c j).2) w

/-- Lemma transfer, with literal containment at every internal level. -/
theorem transfer (d : TLe y v) (h : CommonTest y v) (p : RandomMinimum y m) :
    ∃ V W, UniformOpen v V ∧ UniformOpen (jump y) W ∧ Budget W ∧
      ∀ n, OpenAt V n m ∧ ∀ t, OpenAt V n t → OpenAt W n t :=
  transfer_rational d h p.1 p.rational

theorem transfer_twoTests (d : TLe y v) (h : CommonTest y v) (p : RandomMinimum y m) :
    TwoTests y v m := by
  obtain ⟨V,W,a,b,e,c⟩ := transfer d h p
  exact ⟨V,W,a,b,e,fun j => ⟨(c j).1,fun k => ⟨finiteOpen 0,empty_legal k,
    fun t g => (g.2 ((c j).2 t g.1)).elim⟩⟩⟩

theorem commonTest_iff (d : TLe y v) :
    CommonTest y v ↔ ∀ m, RandomMinimum y m → TwoTests y v m := by
  refine ⟨fun h _ p => transfer_twoTests d h p,fun g => ?_⟩
  obtain ⟨m,h⟩ := exists_randomMinimum y
  exact ⟨m,h.1,h.rational,g m h⟩

end FirstJump.Transfer.Internal
