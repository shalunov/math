import IU883Charts
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {X : Event M} {U V' : Family M}

def ModOutput (x : Real M) (p n : N M) :=
  ∃ k, ∀ y, Close x y k → Total y p → Close (result x p) (result y p) n

theorem mod_output (h : Total x p) (n : N M) : ModOutput x p n := by
  have d : D (base M) (fun t => ModOutput x p (asN M t)) := by
    apply D.exN
    apply D.allR
    have y' := RV.view (V.last (base M).up)
    exact (Causal.close_d (RV.const x) y' (Num.norm (V.last _)).up).imp
      ((total_d y' (Num.const p)).imp
        (Causal.close_d (RV.const _) (result_v y' (Num.const p)) (Num.norm (V.root M)).up.up))
  apply D.ind (r:=ModOutput x p) d _ _ n
  · exact ⟨0,fun _ _ _ _ l => (lt0 _ l).elim⟩
  · rintro i ⟨k,u⟩
    obtain ⟨l,t'⟩ := result_local h i
    refine ⟨plus k l,fun y e b j f => ?_⟩
    rcases ltS.mp f with rfl|a'
    · exact t' y (restrict_close e (leQ _ _)) b
    · exact u y (restrict_close e (leP _ _)) b j a'

theorem program_chart (M : Model.{u}) :
    Chart (fun (p : N M) x => Total x p) (fun p x => result x p) :=
  ⟨fun q h => result_v h q,fun _ _ => mod_output⟩

theorem total_borel (M : Model.{u}) : Borel (fun (p : N M) x => Total x p) := by
  have b : Borel (fun t x => Test x (lo t) (hi t) : Event M) := by
    apply Borel.basic
    · intro Δ B j z l' y'; exact test_d y' l'.lo l'.hi
    · exact fun _ _ => test_open
  apply b.all.congr
  intro i x; simp only [lo_cp,hi_cp,total_test]

def Domain (X : Event M) (U : Family M) : Event M :=
  fun t x => X (lo t) x ∧ Total (U (lo t) x) (hi t)

theorem Chart.domain (d : Chart X U) (h : Borel X) : Borel (Domain X U) := by
  let P : Event M := fun t x => Test (U (lo (lo t)) x) (hi (lo t)) (hi t)
  have b : Borel (fun t x => X (lo (lo t)) x ∧ P t x) := by
    apply h.left.left.relative
    · intro Δ B j z l' y'; exact test_d (d.defn l'.lo.lo y') l'.lo.hi l'.hi
    · intro i x a' e
      obtain ⟨k,t'⟩ := test_open e
      obtain ⟨l,c⟩ := d.cont _ _ a' k
      exact ⟨l,fun y r b' => t' _ (c y r b')⟩
  apply b.all.congr
  intro i x
  simp only [P,Domain,lo_cp,hi_cp,total_test]
  exact ⟨fun t => ⟨(t 0).1,fun n => (t n).2⟩,fun ⟨a',e⟩ n => ⟨a',e n⟩⟩

theorem Chart.run (d : Chart X U) :
    Chart (Domain X U) (fun i x => result (U (lo i) x) (hi i)) := by
  refine ⟨fun j z => result_v (d.defn j.lo z) j.hi,?_⟩
  intro i x e n
  obtain ⟨k,t'⟩ := mod_output e.2 n
  obtain ⟨l,c⟩ := d.cont _ _ e.1 k
  exact ⟨l,fun y r b' => t' _ (c y r b'.1) b'.2⟩

theorem out_iff (x y : Real M) (p : N M) :
    Out x p y ↔ Total x p ∧ result x p = y := by
  refine ⟨fun h => ⟨?_,output_eq h⟩,fun ⟨t,e⟩ => e ▸ output t⟩
  obtain ⟨F,t,_⟩ := h; exact ⟨F,t⟩

/-- Enumerate *all* internal programs in the variable right-hand oracle.
The domain is tested before comparing the two infinite outputs. -/
theorem Chart.le (d : Chart X U) (e : Chart X V') (h : Borel X) :
    Borel (fun i x => X i x ∧ TLe (U i x) (V' i x)) := by
  have v := d.left.restrict (Y:=Domain X V') (fun _ _ t => t.1)
  apply (e.run.equal v (e.domain h)).any.congr
  intro i x
  simp only [Domain,lo_cp,hi_cp,enumerates,out_iff]
  exact ⟨fun ⟨j,⟨a',t⟩,b'⟩ => ⟨a',j,t,b'⟩,fun ⟨a',j,t,b'⟩ => ⟨j,⟨a',t⟩,b'⟩⟩

theorem Chart.same (d : Chart X U) (e : Chart X V') (h : Borel X) :
    Borel (fun i x => X i x ∧ degree (U i x) = degree (V' i x)) := by
  apply ((d.le e h).and (e.le d h)).congr
  intro i x
  rw [degree_eq]
  exact ⟨fun ⟨⟨a',t⟩,_,b'⟩ => ⟨a',t,b'⟩,fun ⟨a',t,b'⟩ => ⟨⟨a',t⟩,a',b'⟩⟩

end IU883.Global
