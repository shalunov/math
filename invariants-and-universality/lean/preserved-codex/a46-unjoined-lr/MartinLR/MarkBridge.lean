import MartinLR.Wang
import MartinLR.Fixed
import FirstJump.Minima.Internal.Presentation

/-! Translate between the actual row-order and A.4.5 presentations.
Normalize every redundant cylinder name before applying a prefix test. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem effective_iff : Marks.Effective x P ↔ EffectivelyClosed x P := by
  constructor
  · rintro ⟨f,h,v⟩
    let Q := fun i : N M => f (Cyl (sample (hi i)) (lo (hi i))) = 0
    have d : Check (bit x) Q :=
      Check.eq (h.ap (Computes.tab (r:=fun i => bit (sample (hi i))) ident.right.left
        (samplePC ident.left.right ident.right))) (kon 0)
    have c (i) : bit (Hyp.pack Q) i = 1 ↔ Q i := pack_iff d.localPred i
    refine ⟨Hyp.pack Q,read_tape (d.congr fun i => (c i).symm),fun z => ?_⟩
    have u (w) : Mark (Hyp.pack Q) 0 w ↔ f (Cyl (sample w) (lo w)) = 0 := by
      apply bit_one.symm.trans
      rw [c]; unfold Q; rw [hi_cp]
    rw [v]
    constructor
    · rintro g ⟨w,b,r⟩
      have y := (u w).mp b
      rw [cyl_eq ((sample_mem _).same r)] at y
      exact g _ y
    intro g n t
    apply g
    refine ⟨_,(u (Cyl z n)).mpr ?_,own _ _⟩
    have l := agreeCyl (sample_mem (Cyl z n))
    rw [show lo (Cyl z n) = n from lo_tab _ _,←cyl_eq l]
    exact t
  rintro ⟨U,h,u⟩
  obtain ⟨W,w,g,b⟩ := (uniform_of_le h).normalize
  have d := g.check w (kon 0) ident.left ident
  refine ⟨_,d,fun z => ?_⟩
  dsimp only
  rw [u,←b,covered]
  constructor
  · intro t n y
    have h := zero_test.mp y
    rw [Cyl,lo_tab] at h
    have a := agreeCyl (sample_mem (Cyl z n))
    exact t ⟨n,stageL _ _ _ _ _ (fun i l => (a i l).symm) h⟩
  rintro t ⟨n,y⟩
  apply t n
  apply zero_test.mpr
  rw [Cyl,lo_tab]
  exact stageL _ _ _ _ _ (agreeCyl (sample_mem (Cyl z n))) y

theorem ordinary_minimum :
    Marks.Minimum (natural M) P a ↔ P a ∧ ∀ z, P z → LexLE a z :=
  Wang.minimum_ordinary P a

theorem ordinary_mark :
    Marks.RandomMark x (natural M) a ↔ RandomMinimum x a := by
  unfold Marks.RandomMark RandomMinimum
  apply and_congr_right
  intro _
  exact exists_congr fun _ => and_congr effective_iff ordinary_minimum

theorem relative_tail (k : Full K) (p : Marks.Effective x P) (v : Marks.Minimum o P a)
    (r : MartinLof x a) :
    ∃ y, Marks.RandomMark x (sumOrd o (bits K)) (join a y) ∧
      Marks.Minimum (bits K) (fun z => ¬OpenAt (Joint.test (join x a)) 0 z) y ∧
      MartinLof (join x a) y := by
  obtain ⟨d,_,y,m,q,s⟩ := Marks.relative_extension k p v
  exact ⟨y,⟨vanLambalgen.mpr ⟨r,s⟩,_,d,m⟩,q,s⟩

end MartinLR
