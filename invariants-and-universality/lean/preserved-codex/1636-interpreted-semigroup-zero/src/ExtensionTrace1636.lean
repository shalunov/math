import IU1636Extension
import IntegralTransport1636

/-! The external traces of the internal sets are not closed under
ambient countable unions. This concerns even arbitrary (possibly huge)
external spaces with measurable singletons, and is independent of CH.
The nonstandard index is supplied by the immutable donor. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name EastonGround IU1632 Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def numeral (n : ℕ) := obj U (vn n)

theorem missing_numeral (w : Index A ℕ) (hw : ∀ n, ¬U.holds (w.piece n)) :
    ∃ y ∈ omega U, ∀ n, y ≠ numeral U n := by
  let f (x : Name A) := ⨆ n, w.piece n ⊓ beq x (vn n)
  have h : Stable f := Stable.any fun _ => (Stable.const _).and (Stable.eq _)
  have hf : (⊤ : A) ≤ ⨆ x, f x := by
    rw [← w.total]
    exact iSup_le fun n => le_iSup_of_le (vn n) (le_iSup_of_le n (le_inf le_rfl reflN))
  obtain ⟨x,hx⟩ := (witness U h).mp (U.up hf U.top)
  refine ⟨obj U x,U.up (iSup_mono fun n => le_inf le_top inf_le_right) hx,fun n hn => ?_⟩
  refine hw n (U.up (h x (vn n) |>.trans ?_) (U.meet ((eq_obj U).mp hn) hx))
  refine iSup_le fun i => ?_
  by_cases e : n = i
  · subst i;exact inf_le_left
  · exact inf_le_right.trans (((finite_list.apart n i e).le).trans bot_le)

theorem cut_not_set (h : ∃ y ∈ omega U, ∀ n, y ≠ numeral U n) :
    ¬ ∃ S : Obj U, ∀ x, x ∈ S ↔ ∃ n, x = numeral U n := by
  rintro ⟨S,e⟩
  have hi : Inductive S := by
    refine ⟨(e _).mpr ⟨0,rfl⟩,fun y hy => ?_⟩
    obtain ⟨n,rfl⟩ := (e _).mp hy
    exact (e _).mpr ⟨n+1,adj_at U _ _⟩
  obtain ⟨y,hy,g⟩ := h
  obtain ⟨n,en⟩ := (e _).mp (least_inductive U hi _ hy)
  exact g n en

def onePoint {U : Ultra A} (x : Obj U) := adj x (null U)
theorem onePoint_inj {x y : Obj U} (h : onePoint x = onePoint y) : x = y := by
  have a : x ∈ onePoint y := h ▸ (mem_adj U x (null U) x).mpr (.inl rfl)
  exact ((mem_adj U ..).mp a).resolve_right (not_null U x)

theorem point_map :
    ∃ F : Obj U, Inj F (omega U) (reals U) := by
  obtain ⟨G,s,i,_⟩ := natural_order U
  obtain ⟨H,hh,e⟩ := inverse U s i
  obtain ⟨J,hJ,r⟩ := relation U (naturals U) (reals U)
    (Q := fun x y => y = onePoint x)
    (fun x y => beq y (insertTop x empty))
    (fun _ => fun _ _ => transN inf_le_right (insertTop_congr inf_le_left reflN))
    (fun _ => Stable.eq _) (fun x y => by rw [onePoint,null,adj_at,eq_obj])
  have j : Arr J (naturals U) (reals U) := by
    refine ⟨hJ,fun x hx => ?_⟩
    have h : onePoint x ∈ reals U := by
      refine (mem_power U ..).mpr fun y hy => ?_
      exact (((mem_adj U ..).mp hy).resolve_right (not_null U y)).symm ▸ hx
    exact ⟨_,⟨h,(r ..).mpr ⟨hx,h,rfl⟩⟩,fun _ hz => ((r ..).mp hz.2).2.2⟩
  obtain ⟨F,f,t⟩ := compose U hh j
  refine ⟨F,f,fun x hx y hy z a b => ?_⟩
  obtain ⟨u,hu,k⟩ := hh.value hx
  obtain ⟨v,hv,l⟩ := hh.value hy
  obtain ⟨p,_,jp⟩ := j.value hu
  obtain ⟨q,_,jq⟩ := j.value hv
  have ep := (f.unique a (t _ _ _ k jp)).trans ((r ..).mp jp).2.2
  have eq := (f.unique b (t _ _ _ l jq)).trans ((r ..).mp jq).2.2
  rw [onePoint_inj U (ep.symm.trans eq)] at k
  exact s.1.unique ((e ..).mpr k) ((e ..).mpr l)
end IU.Model1636.Extension
