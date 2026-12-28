import ExtensionFunctions1636

/-! Coding every internal sequence of reals by a real. Agreement on
standard coordinates in the quotient would not suffice. All coordinates
are quantified by one Boolean meet before taking the quotient. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}

def slice (x : RealName A) (n : ℕ) : RealName A := fun m => x (Nat.pairEquiv (n,m))
def seqName (x : RealName A) := zipName num (fun n => real (slice x n))

theorem seq_arr (x : RealName A) :
    Arr (obj U (seqName x)) (naturals U) (reals U) := by
  rw [reals,naturals,basis,power_obj]
  refine zip_arr U num_list (s := fun n => real (slice x n)) fun i => ?_
  rw [power_at]
  exact (subset_typed (fun j : NatIndex => slice x i j.down)).ge

theorem seq_sub {x y : RealName A} (h : p ≤ beq (real x) (real y)) (z : Name A) :
    p ⊓ mem z (seqName x) ≤ mem z (seqName y) := by
  rw [seqName,zipName,list_mem,inf_iSup_eq,seqName,zipName,list_mem]
  exact iSup_le fun i => le_iSup_of_le i (transN inf_le_right
    (paired reflN (inf_le_left.trans (real_eq.mpr fun m => (real_eq.mp h) (Nat.pairEquiv (i,m))))))

theorem seq_reflect {x y : RealName A} (h : p ≤ beq (seqName x) (seqName y)) :
    p ≤ beq (real x) (real y) := by
  refine real_eq.mpr fun k => ?_
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective k
  have e : p ≤ beq (real (slice x i)) (real (slice y i)) :=
    (le_inf (member' h (zip_one num (fun n => real (slice x n)) i _ _ reflN reflN))
      (zip_one num (fun n => real (slice y n)) i _ _ reflN reflN)).trans
      (zip_single num_list (fun n => real (slice y n)) _ _ _)
  exact (real_eq.mp e) j

def encodeSeq (g : Name A) : RealName A :=
  fun n => realRead g (num (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2

theorem slice_code (g : Name A) (n : ℕ) :
    slice (encodeSeq g) n = realRead g (num n) := by
  funext m;rw [slice,encodeSeq,Nat.pairEquiv.symm_apply_apply]

theorem seq_onto (g : Name A) (h : Arr (obj U g) (naturals U) (reals U)) :
    obj U (seqName (encodeSeq g)) = obj U g := by
  let f (x : Name A) := mem (pair x (real (realRead g x))) g
  have hf : Stable f := fun _ _ =>
    member (paired inf_le_left (real_eq.mpr (read_congr inf_le_left))) inf_le_right
  have he : U.holds (⨅ n, f (num n)) := by
    have ha : U.holds (⨅ x : Name A, mem x (omegaName A) ⇨ f x) := by
      refine (all_names U ((Stable.inside _).imp hf)).mpr fun x => (implies U).mpr fun hx => ?_
      obtain ⟨y,_,e⟩ := h.value (x := obj U x) hx
      rw [← read_true U h e] at e
      exact (edge_obj U ..).mp e
    exact U.up (le_iInf fun n => ((iInf_le _ (num n)).trans
      ((le_inf le_rfl (num_mem n)).trans himp_inf_le))) ha
  refine (seq_arr U _).ext h ((sub_obj U _ _).mpr (U.up (le_iInf fun n =>
    le_himp_iff.mpr (inf_le_left.trans ?_)) he))
  change ℕ at n
  change _ ≤ mem (pair (num n) (real (slice (encodeSeq g) n))) g
  rw [slice_code];exact iInf_le _ n

theorem sequences {S : Obj U} (hs : FunctionSet S (naturals U) (reals U)) :
    Equip (reals U) S := by
  obtain ⟨G,hG,he⟩ := make_graph U (real_chart U) seqName
    (fun x => (hs _).mpr (seq_arr U x)) fun _ _ =>
      ext_le (seq_sub le_rfl) (seq_sub (revN le_rfl))
  refine ⟨G,⟨hG,fun z hz => ?_⟩,hG,fun a ha b hb t h1 h2 => ?_⟩
  · obtain ⟨g,rfl⟩ := onto U z
    exact ⟨_,(real_chart U).typed (encodeSeq g),by rw [← seq_onto U g ((hs _).mp hz)];exact he _⟩
  · obtain ⟨x,rfl⟩ := (real_chart U).all _ ha
    obtain ⟨y,rfl⟩ := (real_chart U).all _ hb
    have hh := (hG.unique (he x) h1).trans (hG.unique h2 (he y))
    exact (eq_obj U).mpr (U.up (seq_reflect le_rfl) ((eq_obj U).mp hh))

def CountablePower (U : Ultra A) :=
  ∃ S, FunctionSet S (naturals U) (reals U) ∧ Equip (card U lam) S

theorem countable_power (h : Arithmetic U) : CountablePower U := by
  obtain ⟨S,hs⟩ := function_set U (naturals U) (reals U)
  exact ⟨S,hs,equip_trans U h.2.1 (sequences U hs)⟩
end IU.Model1636.Extension
