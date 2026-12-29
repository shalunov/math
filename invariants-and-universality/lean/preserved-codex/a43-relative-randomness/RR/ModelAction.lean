import RR.ModelPaths
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Path
variable {T U : N M → Real M → Real M} {w : N M} {G : M.obj}

def act (T : N M → Real M → Real M) (w n : N M) (x : Real M) :=
  view M (pick M.empty (fun b => ∃ G, Traces T w n x G ∧ b = (atTime M G n).v))

theorem actD (d : FamilyD M T) {W L : Γ → N M} {X : Γ → Real M}
    (a : Num A W) (b : Num A L) (c : RV A X) :
    RV A (fun t => act T (W t) (L t) (X t)) := by
  apply RV.view
  apply V.pick (V.const _)
  apply D.ex
  let g := V.last A.up
  exact (tracesD d a.up.up b.up.up c.up.up g).and
    ((V.last A).up.eq (timeD g b.up.up).v)

theorem Traces.action (t : Traces T w n x G) : act T w n x = atTime M G n := by
  unfold act
  rw [pick_spec (p:=fun b => ∃ H, Traces T w n x H ∧ b = (atTime M H n).v)
    (y:=(atTime M G n).v) ⟨G,t,rfl⟩ ?_,view_eq]
  rintro _ ⟨_,p,rfl⟩
  exact congrArg Real.v (p.unique t)

theorem act0 (d : FamilyD M T) (w : N M) (x : Real M) : act T w 0 x = x := by
  obtain ⟨G,t⟩ := exists_trace d w 0 x
  exact t.action.trans t.1

theorem actS (d : FamilyD M T) (w i : N M) (x : Real M) :
    act T w (S i) x = T (look w i) (act T w i x) := by
  obtain ⟨G,t⟩ := exists_trace d w (S i) x
  rw [t.action,t.2 i (next _),(t.restrict (le_of_lt (next i))).action]

def labels (w n b : N M) := ∀ i, i < n → look w i < b

theorem act_commutes (d : FamilyD M T) (e : FamilyD M U)
    (c : ∀ s, s < m → ∀ x, T s (U j x) = U j (T s x))
    (v : labels w n m) (x : Real M) : act T w n (U j x) = U j (act T w n x) := by
  apply D.ind (r:=fun i => i ≤ n → act T w i (U j x) = U j (act T w i x)) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const n)).imp (eqD (actD d (Num.const _) i (RV.const _))
      (e (Num.const _) (actD d (Num.const _) i (RV.const _))))
  · intro _
    rw [act0 d,act0 d]
  intro i ih l
  rw [actS d,actS d,ih (le_of_lt (Sle.mp l)),c _ (v _ (Sle.mp l))]

def encode (w n : N M) := iter 0 (fun i y => Engine.node (look w i) y) n

theorem step (w : N M) : Step (fun i y => Engine.node (look w i) y) :=
  fun i y => (((Num.const w).look i).cp y).s

theorem encode0 (w : N M) : encode w 0 = 0 := iter_zero _ (step w)
theorem encodeS (w n : N M) :
    encode w (S n) = Engine.node (look w n) (encode w n) := iter_succ _ (step w) _

theorem encodePC (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Computes (Null M) (fun i => encode (a i) (b i)) :=
  loop (s:=fun t i y => Engine.node (look (a t) i) y) v (kon _)
    (((u.ap ident.left).look ident.right.left).pair ident.right.right).succ

theorem encodeD {W L : Γ → N M} (a : Num A W) (b : Num A L) :
    Num A (fun t => encode (W t) (L t)) := by
  apply Num.iter (s:=fun t i y => Engine.node (look (W t) i) y) (Num.const _) b
  exact ((a.up.up.look (Num.norm (V.last A)).up).cp (Num.norm (V.last _))).s

end Path

end Listing
end RR.Internal
