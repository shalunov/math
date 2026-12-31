import MartinLR.Hyp.Least
import RR.ModelJointLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

namespace Marks
open RR.Internal Computes
variable {a b c d : Fn M} {z U b' : Real M}

theorem join_agree (h : Agree x y n) (g : Agree b' z n) :
    Agree (join x b') (join y z) (ev n) := by
  have small {j : N M} (u : ev j < ev n) : j < n :=
    (split_lt _ _).resolve_right (fun t => nlt (sum_mono t t) u)
  intro j l
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec _ _ i).1.trans (h _ (small l))).trans (join_spec _ _ i).1.symm
  exact ((join_spec _ _ i).2.trans (g _ (small (trans (next _) l)))).trans (join_spec _ _ i).2.symm

theorem interleave (h : Computes s a) (g : Computes s b) (p : Computes s c) :
    Computes s (fun i => bit (join (sample (a i)) (sample (b i))) (c i)) := by
  have v := (compDiv s).ap p
  apply (v.right.ifz (samplePC h v.left) (samplePC g v.left)).cong
  intro i
  obtain ⟨j,t|t⟩ := parity (c i)
  · simp only [t,div_even,lo_cp,hi_cp,ite_true]
    exact (join_spec _ _ j).1.symm
  simp only [t,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec _ _ j).2.symm

theorem join_prefix (h : Computes s a) (g : Computes s b) (p : Computes s c) :
    Computes s (fun i => Cyl (join (sample (a i)) (sample (b i))) (c i)) :=
  Computes.tab (r:=fun i => bit (join (sample (a i)) (sample (b i)))) p
    (interleave (h.ap ident.left) (g.ap ident.left) ident.right)

theorem stage_test (X : Real M) (h : Computes (bit X) a) (g : Computes (bit X) b)
    (p : Computes (bit X) c) (q : Computes (bit X) d) :
    Check (bit X) (fun i => stage (Joint.test X) (a i) (b i) (join (sample (c i)) (sample (d i)))) := by
  have e := Computes.tab (r:=fun _ => bit X) g ((Computes.self (bitIn X)).ap ident.right)
  apply (Joint.stage_check e h g (join_prefix p q g)).congr
  intro i
  have l := agreeCyl (a:=X) (sample_mem (Cyl X (b i)))
  unfold Cyl at l
  rw [← Joint.same_stage l]
  have v := agreeCyl (sample_mem (Cyl (join (sample (c i)) (sample (d i))) (b i)))
  exact ⟨stageL _ _ _ _ _ (fun j u => (v j u).symm),stageL _ _ _ _ _ v⟩

def Fiber (X : Real M) (j w : N M) :=
  ∀ y, stage (Joint.test X) j (ev (lo w)) (join (sample w) y)

theorem fiberPC (X : Real M) :
    Check (bit X) (fun i => Fiber X (lo i) (hi i)) := by
  let Q := fun i v => stage (Joint.test X) (lo i) (ev (lo (hi i))) (join (sample (hi i)) (sample v))
  have b := ident (o:=bit X) |>.left.right.left
  have v := checkEvery (T:=Q) (stage_test X ident.left.left (b.add b) ident.left.right ident.right)
    (lastWordPC ident.right.left).succ
  apply v.congr
  intro i
  refine ⟨fun t y => ?_,fun t w _ => t (sample w)⟩
  have a := t (Cyl y (lo (hi i))) (ltS.mpr (level_le _ _ ⟨y,rfl⟩))
  have r := agreeCyl (sample_mem (Cyl y (lo (hi i))))
  exact stageL _ _ _ _ _ (join_agree (fun _ _ => rfl) (fun j l => (r _ l).symm)) a

def projected (X : Real M) (i : N M) :=
  if Fiber X (lo i) (hi i) then cp 1 (hi i) else cp 0 0

theorem projPC (X : Real M) : Computes (bit X) (projected X) :=
  (fiberPC X).choose ((kon 1).pair ident.right) (kon _)

theorem projMark (u : Enumerates (projected x) U) (j w : N M) :
    Mark U j w ↔ Fiber x j w := by
  rw [u]
  simp only [projected,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,h⟩
    split at h
    · rw [← (cp_inj h).2];assumption
    exact (nz (cp_inj h).1.symm).elim
  exact fun p => ⟨w,ite_eq_left p⟩

theorem projHit (u : Enumerates (projected x) U) (j n : N M) (a : Real M)
    (p : stage U j n a) (b : Real M) : stage (Joint.test x) j (ev n) (join a b) := by
  obtain ⟨w,l,m,h⟩ := p
  apply stage_mono (sum_mono l l)
  exact stageL _ _ _ _ _ (join_agree ((sample_mem w).same h) (fun _ _ => rfl))
    ((projMark u _ _).mp m b)

theorem projBudget (u : Enumerates (projected x) U) : Budget U := by
  intro j n
  let F := fun w => Cyl (join (sample (lo w)) (sample (hi w))) (ev n)
  have d : Inside F := (join_prefix (s:=bit x) ident.left ident.right (kon (ev n))).1
  have l : stretch (charge U j n) n ≤ charge (Joint.test x) j (ev n) := by
    apply (copy_count (hit_pred _ _ _) (hit_count U j n) n).le (hit_count _ _ _) d
    · rintro _ ⟨w,v,rfl,⟨a,rfl,p⟩,_⟩
      simp only [F,lo_cp,hi_cp]
      exact ⟨_,rfl,projHit u _ _ _ (stageL _ _ _ _ _ (agreeCyl (sample_mem _)) p) _⟩
    rintro _ _ ⟨w,v,rfl,p,t⟩ ⟨w',v',rfl,p',t'⟩ e
    simp only [F,lo_cp,hi_cp] at e
    have a : Agree (join (sample w) (sample v)) (join (sample w') (sample v')) (ev n) :=
      agreeCyl (by rw [e];exact own _ _)
    have b : Agree (sample w) (sample w') n := fun i q =>
      ((join_spec _ _ i).1.symm.trans (a _ (trans (next _) (evlt q)))).trans (join_spec _ _ i).1
    have c : Agree (sample v) (sample v') n := fun i q =>
      ((join_spec _ _ i).2.symm.trans (a _ (evlt q))).trans (join_spec _ _ i).2
    apply congr (congrArg cp (((level_iff _ _).mp (hit_level p)).trans
      ((cyl_eq b).trans ((level_iff _ _).mp (hit_level p')).symm)))
    exact (((level_iff _ _).mp t).trans ((cyl_eq c).trans ((level_iff _ _).mp t').symm))
  have e := ll (stretch_mono (S j) l) ((Joint.exact_mass x j (ev n)).2)
  rw [stretch_swap,ev,pow,stretch_assoc] at e
  exact cancel_stretch e

/-- A random first block has a nonempty section of some effectively
closed universal level of the full product. No independence assumption. -/
theorem random_section (r : MartinLof x y) :
    ∃ j z, ¬ OpenAt (Joint.test x) j (join y z) := by
  obtain ⟨U,u⟩ := represents (projPC x).1
  obtain ⟨j,v⟩ := r _ U (projPC x) u (projBudget u)
  let Q := fun z n => ¬stage (Joint.test x) j (ev n) (join y z)
  have d : SliceD M Q := fun z n => (stageD (RV.const _) (Num.const _) (n.add n)
    ((RV.const _).join z)).neg
  have live (n) : ∃ z, Q z n := by
    apply Classical.byContradiction
    intro p
    apply v
    refine ⟨Cyl y n,(projMark u j _).mpr ?_,own _ _⟩
    intro z
    rw [Cyl,lo_tab]
    exact stageL _ _ _ _ _ (join_agree (agreeCyl (sample_mem _)) (fun _ _ => rfl))
      (not_not.mp fun q => p ⟨z,q⟩)
  have cl (z n) (a : ¬Q z n) : ∃ k, ∀ s, Agree z s k → ¬Q s n :=
    ⟨n,fun _ l q => q (stageL _ _ _ _ _ (join_agree (fun _ _ => rfl) l) (not_not.mp a))⟩
  obtain ⟨z,h⟩ := compact (Q:=Q) d
    (fun _ _ _ l v u => v (stage_mono (sum_mono l l) _ u)) cl live
  refine ⟨j,z,fun a => ?_⟩
  obtain ⟨n,b⟩ := (covered _ _ _).mp a
  exact h n (stage_mono (leP _ _) _ b)

end Marks
end MartinLR.Hyp
