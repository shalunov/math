import CohenCut.Family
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

theorem sameD (x : RV C X) (y : RV C Y) : D C (fun z => X z = Y z) :=
  (x.v.eq y.v).congr (fun _ => ⟨Real.ext,fun t => congrArg Real.v t⟩)

def Tower (x : Real M) (d : N M) (H : M.obj) :=
  entry M H 0 = x ∧ ∀ j, j < d → entry M H (S j) = jump (entry M H j)

theorem towerD {F : Γ → M.obj} (x : RV C X) (i : Num C I) (g : IU823FO.V C F) :
    D C (fun z => Tower (X z) (I z) (F z)) := by
  apply (sameD (entryD g (Num.const _)) x).and
  apply D.allN
  let n := Num.norm (IU823FO.V.last C)
  exact (n.lt i.up).imp (sameD (entryD g.up n.s) (jumpD (entryD g.up n)))

theorem update_entry (H : M.obj) (k : N M) (x : Real M) :
    ∃ J : M.obj, ∀ n, entry M J n = if n = k then x else entry M H n := by
  let f (n : N M) := if n = k then x else entry M H n
  let n := Num.norm (IU823FO.V.root M)
  have d : FnV (base M) (fun a => bit (f (asN M a))) := by
    have e : FnV (base M) (fun a j => if asN M a = k then bit x j else
        bit (entry M H (asN M a)) j) :=
      Num.cond (n.up.eq (Num.const _)) (bitD (RV.const _) (Num.norm (IU823FO.V.last _)))
        (bitD (entryD (IU823FO.V.const _) n.up) (Num.norm (IU823FO.V.last _)))
    have t : (fun a => bit (f (asN M a))) = (fun a j => if asN M a = k then bit x j else
        bit (entry M H (asN M a)) j) := by
      funext a j
      unfold f
      split <;> rfl
    exact t.symm ▸ e
  obtain ⟨J,g⟩ := seq_exists M (f:=fun i => graphOf (bit (f i))) d.graph
  refine ⟨J,fun i => ?_⟩
  rw [entry,IU821FO.row,g,(bitIn _).graph.fun_eq,tape_id]

theorem tower_exists (x : Real M) (d : N M) : ∃ H, Tower x d H := by
  apply D.ind (r:=fun n => ∃ H, Tower x n H) _ _ _ d
  · apply D.ex
    exact towerD (RV.const _) (Num.norm (IU823FO.V.root M)).up (IU823FO.V.last _)
  · obtain ⟨H,g⟩ := update_entry M.empty 0 x
    exact ⟨H,by rw [g,ite_eq_left rfl],fun j h => (lt0 _ h).elim⟩
  rintro n ⟨H,b,h⟩
  obtain ⟨J,t⟩ := update_entry H (S n) (jump (entry M H n))
  refine ⟨J,by rw [t,ite_eq_right (Ne.symm (sn _)),b],fun j l => ?_⟩
  rw [t,t,ite_eq_right (ne_of_lt l)]
  rcases ltS.mp l with rfl|a
  · rw [ite_eq_left rfl]
  rw [ite_eq_right (ne_of_lt (ss.mpr a)),h _ a]

theorem tower_unique {F H : M.obj} (a : Tower x d F) (b : Tower x d H) :
    entry M F d = entry M H d := by
  apply D.ind (r:=fun j => j ≤ d → entry M F j = entry M H j) _ _ _ d (refl _)
  · let i := Num.norm (IU823FO.V.root M)
    exact (i.le (Num.const _)).imp
      (sameD (entryD (IU823FO.V.const _) i) (entryD (IU823FO.V.const _) i))
  · exact fun _ => a.1.trans b.1.symm
  intro j h l
  have g := Sle.mp l
  rw [a.2 j g,b.2 j g,h (le_of_lt g)]

theorem level_exact {H : M.obj} (h : Tower (join y r) d H) (i : N M) :
    levelTruth y r d i ↔ bit (entry M H d) i = 1 := by
  refine ⟨?_,fun p => ⟨H,h.1,h.2,p⟩⟩
  rintro ⟨F,a,b,p⟩
  rw [← tower_unique (F:=F) ⟨a,b⟩ h]
  exact p

end CohenCut
