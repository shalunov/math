import Directed.MaskInverse
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000
variable {T : N M → Real M → Real M}

variable {b₀ : N M}

def request (T : N M → Real M → Real M) (k z e : N M) (x : Real M) :=
  let R := T (lo z) x
  let y := (west M).act (hi z) x
  (∃ j, j < k ∧ TLe (T j y) R) →
    ∃ j, j < k ∧ Finite.Implements R e (bit (T j y))

theorem requestD (g : FamilyD M T) (k : N M) : Requests M (request T k) := by
  intro Γ A _ _ _ i e x
  let r := g i.lo x
  let u := (west M).actD i.hi x
  let j := Num.norm (V.last A)
  apply IU823FO.D.imp
  · apply IU823FO.D.exN
    exact (j.lt (Num.const k)).and (IU823FO.D.TLe (g j u.up) r.up)
  apply IU823FO.D.exN
  exact (j.lt (Num.const k)).and (Program.implementsD r.up e.up (g j u.up))

theorem local_programs (ad : AD M) (g : FamilyD M T) (k m b₀ : N M) :
    ∃ (V : Real M) (t L : N M), Thin (OpenAt V 0) b₀ ∧
    ∀ x, ¬OpenAt V 0 x → ∀ i, i < k → ∀ s, s < m →
      (∃ j, j < k ∧ TLe (T j ((west M).act s x)) (T i x)) →
      ∃ j, j < k ∧ Finite.Implements (T i x) (program t L (cp i s) x)
        (bit (T j ((west M).act s x))) := by
  have a z (_ : z < S (cp k m)) x : ∃ e, request T k z e x := by
    by_cases h : ∃ j, j < k ∧ TLe (T j ((west M).act (hi z) x)) (T (lo z) x)
    · obtain ⟨j,p,u⟩ := h
      obtain ⟨e,w⟩ := Finite.compile u
      exact ⟨e,fun _ => ⟨j,p,w⟩⟩
    exact ⟨0,fun q => (h q).elim⟩
  obtain ⟨V,t,L,p,u⟩ := finite_table ad (requestD g k) b₀ (S (cp k m)) a
  refine ⟨V,t,L,p,fun x r i e s w => ?_⟩
  simpa only [request,lo_cp,hi_cp] using
    u x r (cp i s) (ltS.mpr (cpMono (le_of_lt e) (le_of_lt w)))

def candidate (T : N M → Real M → Real M) (U : Real M) (b₀ k t L n z e : N M) :=
  ∃ x, ¬OpenAt U b₀ x ∧ ∃ i, i < k ∧ Cyl (T i x) n = hi z ∧
    program t L (cp i (lo z)) x = e

theorem candidateD (g : FamilyD M T) (U : Real M) (b₀ k t L n : N M) :
    SeqDef M (candidate T U b₀ k t L n) := by
  intro Γ A _ _ z e
  apply IU823FO.D.exR
  let x := RV.view (V.last A)
  apply IU823FO.D.and (openR U b₀ x).neg
  apply IU823FO.D.exN
  let i := Num.norm (V.last A.up)
  exact (i.lt (Num.const k)).and
    (((cylD (g i x.up) (Num.const n)).eq z.up.up.hi).and
    (((Num.const L).look ((i.cp z.up.up.lo).cp (cylD x.up (Num.const t)))).eq e.up.up))

def chooseProgram (n Q z : N M) := look Q (cp (lo z) (Cyl (sample (hi z)) n))

theorem choose_pc (n Q : N M) : Computes (Null M) (chooseProgram n Q) :=
  (kon Q).look (ident.left.pair
    (Computes.tab (r:=fun z j => bit (sample (hi z)) j) (kon n)
      (samplePC ident.left.right ident.right)))

theorem program_table (g : FamilyD M T)
    (v : ∀ i j, i < k → j < k → Reflects U b₀ T i j t n)
    (m L : N M) : ∃ Q, ∀ i, i < k → ∀ x, ¬OpenAt U b₀ x →
      ∀ s, s < m → ∀ w, n ≤ lo w → Agree (T i x) (sample w) (lo w) →
      chooseProgram n Q (cp s w) = program t L (cp i s) x := by
  let P := candidate T U b₀ k t L n
  have l : SeqDef M P := candidateD g U b₀ k t L n
  let f := fun z => minim (P z)
  have h : Inside f := graph_exists (minD (P:=fun x => P (asN M x))
    (l (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨tab (S (cp m (lastWord n))) f,fun i a x r s u w q p => ?_⟩
  let z := cp s (Cyl (T i x) n)
  have b : z < S (cp m (lastWord n)) :=
    ltS.mpr (cpMono (le_of_lt u) (level_le _ _ ⟨_,rfl⟩))
  have y : ∃ e, P z e := ⟨_,x,r,i,a,by simp only [z,hi_cp],rfl⟩
  have j : P z (f z) := (min_spec (l.row _) y).1
  obtain ⟨y,o,j,e,d,l⟩ := j
  simp only [z,hi_cp,lo_cp] at d l
  have c := own (T j y) n
  rw [d] at c
  obtain ⟨rfl,q'⟩ := v i j a e x y r o (agreeCyl c)
  rw [chooseProgram,lo_cp,hi_cp,←cyl_eq (p.mono q),look_tab h b,←l]
  rw [program,program,cyl_eq q']

end MaskRead

end Directed
