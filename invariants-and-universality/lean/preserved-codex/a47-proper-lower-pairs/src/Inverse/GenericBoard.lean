import Inverse.Cohen
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {G₀ D₀ H : M.obj} {J L : Real M → M.obj}

def ccode (Q Y W : Real M) := ∃ X D₀, W = join X (bankTape M D₀) ∧ crow Q Y X D₀

theorem ccodeD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => ccode (x w) (y w) (z w)) := by
  apply D.exR
  apply D.ex
  let m := (RV.view (V.last A)).up
  let d := V.last A.up
  exact (Representation.eqD c.up.up (m.join (bankD d))).and (crowD a.up.up b.up.up m d)

def crows (B X Z : Real M) (G₀ H : M.obj) :=
  ∀ i, ccode (join B (share X Z i)) (entry M G₀ i) (entry M H i)

theorem chooseCrow (ad : AD M) (w : ∀ i, hasCrow (join B (share X Z i)) (entry M G₀ i)) :
    ∃ H, crows B X Z G₀ H := by
  apply real_choice ad (P:=fun i => ccode (join B (share X Z i)) (entry M G₀ i))
  · exact fun i y => ccodeD ((RV.const B).join (shareD (RV.const X) (RV.const Z) i))
      (entryD (V.const G₀) i) y
  intro i
  obtain ⟨m,d,u⟩ := w i
  exact ⟨_,m,d,rfl,u⟩

theorem ccode.member (h : ccode Q Y W) (i : N M) : genericCut Q Y (memberAt W i) := by
  obtain ⟨X,D₀,rfl,a⟩ := h
  rw [memberAt_join]
  exact a.2.1 i

theorem ccode.meet (h : ccode Q Y W) :
    ∃ m, genericCut Q Y m ∧ (∀ i, degree m ≠ degree (memberAt W i)) ∧
      ∀ i j, i ≠ j → degree (memberAt W i) ≠ degree (memberAt W j) ∧
      degree (join (memberAt W i) (memberAt W j)) = degree Y ∧
      glb (memberAt W i) (memberAt W j) m := by
  obtain ⟨X,D₀,rfl,a⟩ := h
  refine ⟨X,a.1,fun i => ?_,fun i j u => ?_⟩
  · rw [memberAt_join]
    intro p
    have d := a.2.2 i (S i) (ne_of_lt (next _))
    have b := ((degree_eq _ _).mp p).2.trans d.2.2.1
    exact (a.2.1 (S i)).2.2.1 (((degree_eq _ _).mp d.1).2.trans (join_le b (TLe.refl _)))
  rw [memberAt_join,memberAt_join]
  refine ⟨?_,a.2.2 i j u⟩
  intro p
  exact (a.2.1 i).2.2.1 (((degree_eq _ _).mp (a.2.2 i j u).1).2.trans
    (join_le (TLe.refl _) ((degree_eq _ _).mp p).2))

theorem ccode.none (h : ccode Q Y W) (i j : N M) :
    decoder (memberAt W i) (memberAt W j) = none := by
  apply decoder_none.mpr
  by_cases e : i = j
  · subst j
    exact undefined_comparable (TLe.refl _)
  rintro ⟨U,V,p⟩
  obtain ⟨_,_,_,m⟩ := h.meet
  exact base_empty (h.member i) ⟨U,p.1.1.chg (TLe.refl _) (m i j e).2.1 rfl⟩

theorem crows.pair (h : crows B X Z G₀ H) (a : board J B P R T X Z G₀)
    (e : i ≠ j) (s t : N M) :
    let C := memberAt (entry M H i) s
    let E := memberAt (entry M H j) t
    degree (join C E) = degree T ∧
      Base C (join C E) (entry M G₀ i) ∧ Base E (join C E) (entry M G₀ j) := by
  have u := (h i).member s
  have v := (h j).member t
  exact (a.2 i j e).2 _ _ ⟨u.1,u.2.1⟩ ⟨v.1,v.2.1⟩

theorem crows.decode (h : crows B X Z G₀ H) (a : board J B P R T X Z G₀)
    (e : i ≠ j) (s t : N M) :
    let C := memberAt (entry M H i) s
    let E := memberAt (entry M H j) t
    (∃ U V, decoder C E = some (U,V) ∧ degree U = degree (entry M G₀ i) ∧
      degree V = degree (entry M G₀ j)) ↔
      ¬ blocked C T (entry M G₀ i) ∧ ¬ blocked E T (entry M G₀ j) := by
  obtain ⟨p,u,v⟩ := h.pair a e s t
  dsimp only
  rw [←decoder_spec,←least_test (u.chg (TLe.refl _) p rfl),
    ←least_test (v.chg (TLe.refl _) p rfl)]
  exact ⟨fun l => ⟨l.1.chg rfl p rfl,l.2.chg rfl p rfl⟩,
    fun l => ⟨l.1.chg rfl p.symm rfl,l.2.chg rfl p.symm rfl⟩⟩

/-- Under exactly the translated cone image and eventual double-jump
hypotheses, obtain the vertex array and all common-meet generic rows.
The C rows assert no additional hidden-base property. -/
theorem inverse_generic_board (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (A₀ : Real M) :
    ∃ b₀, TLe A₀ b₀ ∧ ∀ B, TLe b₀ B →
      ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
        ∃ S Z G₀ D₀, board (composed M H L) B P r T S Z G₀ ∧ crows B S Z G₀ D₀) := by
  obtain ⟨b,r⟩ := printed_roots ad f v h
  refine ⟨join A₀ (join b P),join_l _ _,fun B l => ?_⟩
  have t := (join_r _ _).trans l
  have d : BiRegion M (fun X => hasCrow (join B X)) :=
    fun x y => hasCrowD ((RV.const B).join x) y
  obtain ⟨k,q⟩ := array_exists ad (composed_degree f g) (translated_comp ad g v h) d
    (fun _ => generic_rows ad _) B
  refine ⟨k,((random_ae P).both q).mono ?_⟩
  rintro x ⟨u,m⟩
  refine ⟨u,fun T z => ?_⟩
  obtain ⟨S,Z,G₀,a⟩ := m T z
  obtain ⟨D₀,w⟩ := chooseCrow (B:=B) (X:=S) (Z:=Z) (G₀:=G₀) ad (fun i => (a.2 i).2.2.2)
  exact ⟨S,Z,G₀,D₀,toBoard a ((join_r _ _).trans t)
    (fun Y l' => r Y (((join_l _ _).trans t).trans l')),w⟩

end Inverse
