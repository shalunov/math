import CohenInternal.Majority
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Representation (indexed indexedD compile_op)
variable {Z₀ : Γ → N M} {x : Γ → Real M}

theorem openCodeD (i : Num C I) (j : Num C J) (b : RV C x) :
    D C (fun z => OpenCode (I z) (J z) (x z)) :=
  (bitD (indexedD i (Listing.graphD b)) j).eq (Num.const _)

theorem gateD (W : Real M) (i : Num C I) (a : Num C J) (c : Num C Z₀) :
    D C (fun z => Gate W (I z) (J z) (Z₀ z)) := by
  apply D.allN;apply allR
  let q := (Num.norm (V.last C)).up
  let b := RV.view (V.last C.up)
  let f := (bitD (RV.const W) i.up.up).eq (Num.const 1)
  let h := (c.up.up.cp q).cp (q.hi.look i.up.up)
  let t := Listing.graphD b
  let l := (projectL (universalOp M) ident.left ident.right).definition h t
  let r := (projectC (universalOp M) ident.left ident.right).definition h t
  apply D.iff (openCodeD a.up.up q b)
  simp only [lo_cp,hi_cp] at l r
  exact (f.imp l).and (f.neg.imp r)

/-- Entry i reads the oracle after i letters have been supplied. The
parameter q carries both the event index and the entire cylinder tuple. -/
def Gates (W : Real M) (n e s : N M) :=
  look s n = e ∧ ∀ i, i < n → Gate W i (look s i) (look s (S i))

theorem gatesD (W : Real M) (i : Num C I) (e : Num C J) (s : Num C Z₀) :
    D C (fun z => Gates W (I z) (J z) (Z₀ z)) := by
  apply D.and ((s.look i).eq e)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt i.up).imp (gateD W j (s.up.look j) (s.up.look j.s))

theorem gates_exist (W : Real M) (n : N M) : ∀ e, ∃ s, Gates W n e s := by
  apply D.ind (r:=fun m => ∀ e, ∃ s, Gates W m e s) _ _ _ n
  · apply D.allN;apply D.exN
    exact gatesD W (Num.norm (V.root M)).up.up (Num.norm (V.last (base M))).up
      (Num.norm (V.last (base M).up))
  · intro e
    exact ⟨tab 1 (fun _ => e),look_tab (kon (o:=Null M) e).1 (next 0),
      fun i h => (lt0 _ h).elim⟩
  intro m ih e
  obtain ⟨a,g⟩ := gate_exists W m e
  obtain ⟨s,b,u⟩ := ih a
  let f := fun j => if j = S m then e else look s j
  have d : Inside f := by
    let j := Num.norm (V.root M)
    exact graph_exists (Num.cond (j.eq (Num.const _)) (Num.const _) ((Num.const _).look j))
  let t := tab (S (S m)) f
  have last : look t (S m) = e := (look_tab d (next _)).trans (ite_eq_left rfl)
  have prior (j) (l : j < S m) : look t j = look s j :=
    (look_tab d (IU823FO.trans l (next _))).trans (ite_eq_right (ne_of_lt l))
  refine ⟨t,last,fun j h => ?_⟩
  rw [prior j h]
  rcases ltS.mp h with rfl|v
  · rw [last,b];exact g
  rw [prior _ (ss.mpr v)]
  exact u j v

theorem compile_gates (W : Real M) (n : N M) (p : Op M) :
    ∃ s, (∀ q (B : Real M), OpenCode (look s n) q B ↔ Hits p (graph B) q) ∧
      ∀ i, i < n → Gate W i (look s i) (look s (S i)) := by
  obtain ⟨e,b⟩ := compile_op p
  obtain ⟨s,h,t⟩ := gates_exist W n e
  refine ⟨s,fun q B => ?_,t⟩
  rw [h,OpenCode,b,run_spec]

end CohenWords.Internal
