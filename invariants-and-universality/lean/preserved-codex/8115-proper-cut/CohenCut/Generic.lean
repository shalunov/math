import CohenCut.Columns
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}
open Consumer

theorem marks {P : N M → N M → Prop} (h : Check (bit B) (fun i => P (lo i) (hi i))) :
    ∃ U, TLe U B ∧ ∀ i w, Mark U i w ↔ P i w := by
  obtain ⟨U,t⟩ := mark_set P (h.localPred (Num.norm (IU823FO.V.root _)))
  refine ⟨U,read_tape (h.congr ?_),t⟩
  intro i
  rw [← t,Mark,full_pair,bit_one]

def pad (f : Fn M) (i w : N M) :=
  ∃ t, t < lo w ∧ lo (f (cp i t)) = 1 ∧ lo (hi (f (cp i t))) ≤ lo w ∧
    InCyl (sample w) (hi (f (cp i t)))

theorem padPC (u : Computes (bit B) f) :
    Check (bit B) (fun i => pad f (lo i) (hi i)) := by
  unfold pad
  apply checkSome _ ident.right.left
  have a := u.ap (ident.left.left.pair ident.right)
  exact (Check.eq a.left (kon 1)).both
    ((Check.le a.right.left ident.left.right.left).both (inCylPC ident.left.right a.right))

theorem pad_open (v : Enumerates f W) (g : ∀ j w, Mark U j w ↔ pad f j w) (j : N M) :
    OpenAt U j = OpenAt W j := by
  funext z
  apply propext
  constructor
  · rintro ⟨w,k,a⟩
    obtain ⟨t,_,p,l,b⟩ := (g _ _).mp k
    exact ⟨_,(v _ _).mpr ⟨t,by rw [← p,full_pair]⟩,
      b.transfer (((sample_mem _).same a).mono l)⟩
  rintro ⟨w,k,a⟩
  obtain ⟨t,p⟩ := (v _ _).mp k
  let n := plus (S t) (lo w)
  refine ⟨Cyl z n,(g _ _).mpr ⟨t,?_,?_⟩,own _ _⟩
  · rw [Cyl,lo_tab];exact tll (next _) (leP _ _)
  simp only [p,lo_cp,hi_cp,show lo (Cyl z n) = n from lo_tab _ _]
  exact ⟨trivial,leQ _ _,a.transfer ((sample_agrees z _).mono (leQ _ _))⟩

theorem generic_iff (B G : Real M) :
    OneGeneric B G ↔ ∀ f U, Computes (bit B) f → Enumerates f U → ∀ j, regular (OpenAt U j) G := by
  constructor
  · intro h f U u v j
    obtain ⟨W,d,w⟩ := marks (P:=pad f) (padPC u)
    rw [← pad_open v w j]
    exact h W d j
  exact fun h U t => h _ _ (emitAllPC t) (registers U)

theorem generic_proper (u : OneGeneric B G) : ¬TLe G B := by
  intro h
  have d : Check (bit B) (fun p => ¬InCyl G (hi p)) := by
    apply Check.neg
    apply Check.congr (agreePC (Digits.fixed h) (Digits.word ident.right) ident.right.left)
    intro p
    simp only [Agree,InCyl,sample_bit]
  obtain ⟨U,t,z⟩ := marks (P:=fun _ v => ¬InCyl G v) d
  rcases u U t 0 with ⟨w,a,g⟩|⟨k,r⟩
  · exact (z _ _).mp a g
  have q (b : N M) (a : b = 0 ∨ b = 1) : bit G k = b := by
    obtain ⟨x,v,e⟩ := Exit.bit_split G k b a
    apply Classical.byContradiction
    intro n
    apply r x v
    exact ⟨Cyl x (S k),(z _ _).mpr fun c => n (((agreeCyl c) k (next _)).symm.trans e),own _ _⟩
  exact nz ((q 1 (.inr rfl)).symm.trans (q 0 (.inl rfl)))

theorem generic_residual (B : Real M) : residual (OneGeneric B) := by
  let F (i : N M) := OpenAt (Program.readout B (lo i)) (hi i)
  have d : ChoiceDef M F := fun i x => openD (Program.readoutD (RV.const B) i.lo) i.hi x
  apply (regular_all d (fun _ => openO _ _)).map
  intro G g U t j
  obtain ⟨e,p⟩ := program_of_le t
  simpa only [F,lo_cp,hi_cp,Program.readout_exact p] using g (cp e j)

theorem genericD (u : RV C X) (v : RV C Y) :
    D C (fun z => OneGeneric (X z) (Y z)) := by
  apply D.allR
  let s := RV.view (IU823FO.V.last C)
  apply (D.TLe s u.up).imp
  apply D.allN
  let a := Num.norm (IU823FO.V.last C.up)
  apply (openD s.up a v.up.up).or
  apply D.exN;apply D.allR
  let t := RV.view (IU823FO.V.last C.up.up.up)
  let b := (Num.norm (IU823FO.V.last C.up.up)).up
  exact (agreeD v.up.up.up.up t b).imp (openD s.up.up.up a.up.up t).neg

end CohenCut
