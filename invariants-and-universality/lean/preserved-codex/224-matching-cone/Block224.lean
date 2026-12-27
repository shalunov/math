import Fibers224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}

def fiberSet (M : Model.{u}) (A₀ Δ j : M.obj) :=
  IU224.onSet M A₀ fun i => read M Δ i = j

theorem in_fiber (i : M.obj) :
    M.mem i (fiberSet M A₀ Δ j) ↔ M.mem i A₀ ∧ read M Δ i = j :=
  IU224.on_iff A₀ (p:=fun i => read M Δ i = j) (by fo) i

def slots (M : Model.{u}) (e A₀ Δ j : M.obj) := book M e (fiberSet M A₀ Δ j)
def width (M : Model.{u}) (A₀ Δ j : M.obj) := pred (card M (fiberSet M A₀ Δ j))

theorem slots_ok (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ) (hj : M.mem j K) :
    (∀ i, M.mem i (fiberSet M A₀ Δ j) ↔ ∃ k, k ≤ width M A₀ Δ j ∧
      read M (slots M e A₀ Δ j) k.v = i) ∧
    ∀ k l, k ≤ width M A₀ Δ j → l ≤ width M A₀ Δ j →
      read M (slots M e A₀ Δ j) k.v = read M (slots M e A₀ Δ j) l.v → k = l := by
  obtain ⟨⟨i,hi⟩,F,h,d⟩ := a₀.2.2.2.1 _ hj
  have fin : FiniteIn M (fiberSet M A₀ Δ j) :=
    (M.ext F (fiberSet M A₀ Δ j) (fun i => (d i).trans (in_fiber i).symm)) ▸ h
  have g := book_spec q (F:=fiberSet M A₀ Δ j)
    ⟨fun _ v => a₀.1 _ ((in_fiber _).mp v).1,fin⟩
  have u := (card_nonempty fin).mp ⟨i,(in_fiber i).mpr hi⟩
  unfold width slots
  rcases casesN (card M (fiberSet M A₀ Δ j)) with l|⟨m,l⟩
  · rw [l] at u; exact (lt0 _ u).elim
  unfold RunsThrough at g
  simp only [l,ltS,pred_s] at g ⊢
  exact g

def mixNoise (M : Model.{u}) (K e A₀ Δ r : M.obj) :=
  rowsOf M K fun j => packedTape M r (slots M e A₀ Δ j) (width M A₀ Δ j)

theorem fiberD {x : Γ → M.obj} (v : V A x) :
    V A (fun t => fiberSet M A₀ Δ (x t)) :=
  IU224.setV A₀ (((V.const Δ).rd (V.last _)).eq v.up.up)

theorem noiseD (r e A₀ Δ : M.obj) : RV (base M)
    (fun j => packedTape M r (slots M e A₀ Δ j) (width M A₀ Δ j)) :=
  packD (V.const _) (bookD (fiberD (V.root _))) (d_card (fiberD (V.root _))).pred

theorem noise_lub (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ)
    (hj : M.mem j K) (r : M.obj) (x : Real M) :
    TLe (IU222FO.row M (mixNoise M K e A₀ Δ r) j) x ↔
      ∀ i, M.mem i (fiberSet M A₀ Δ j) → TLe (IU222FO.row M r i) x := by
  rw [mixNoise,row_rowsOf (noiseD _ _ _ _) hj,pack_le]
  have h := (slots_ok q a₀ hj).1
  constructor
  · intro z i hi
    obtain ⟨k,s,rfl⟩ := (h _).mp hi
    exact z k s
  exact fun z k hk => z _ ((h _).mpr ⟨k,hk,rfl⟩)

theorem addr_pair (n k : N M) : cp (lo (addr n k)) (hi (addr n k)) = addr n k := by
  apply D.ind (r:=fun i => ∀ k, cp (lo (addr i k)) (hi (addr i k)) = addr i k) _ _ _ n k
  · repeat' first | with_reducible apply addrD | fo5
  · intro j; rw [addr0,lo_cp,hi_cp]
  intro i h j
  rcases parity j with ⟨k,rfl|rfl⟩
  · rw [addrEven,lo_cp,hi_cp]
  rw [addrOdd]; exact h _

theorem independent_join (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ)
    {P : M.obj → Prop} (h : Typical M K P) :
    Typical M I (fun r => P (mixNoise M K e A₀ Δ r)) := by
  let z := fun j n => addr (width M A₀ Δ j) n
  let get := fun j n => read M (slots M e A₀ Δ j) (lo (z j n)).v
  have v (j n) (hj : M.mem j K) : M.mem (get j n) A₀ ∧ read M Δ (get j n) = j :=
    (in_fiber _).mp (((slots_ok q a₀ hj).1 _).mpr ⟨_,addr_bound _ _,rfl⟩)
  have u {Γ : Type u} {A : Ctx M Γ} {j k} (d : V A j) (l : Num A k) :
      Num A (fun t => z (j t) (k t)) := addrD (d_card (fiberD d)).pred l
  apply sites h get (fun j n => hi (z j n))
    (fun d l => (bookD (fiberD d)).rd (u d l).lo.v) (fun d l => (u d l).hi)
    (fun _ _ hj => a₀.1 _ (v _ _ hj).1) _ (mixNoise M K e A₀ Δ) (fun r _ => rows_rowsOf (noiseD _ _ _ _))
  · intro r _ j hj n
    rw [mixNoise,row_rowsOf (noiseD _ _ _ _) hj,packBit]; try rfl
  intro j k n l hj hk a b
  have eq : j = k := (v j n hj).2.symm.trans
    ((congrArg (read M Δ) a).trans (v k l hk).2)
  subst k
  have g := (slots_ok q a₀ hj).2 _ _ (addr_bound _ n) (addr_bound _ l) a
  exact ⟨rfl,addr_inj (n:=width M A₀ Δ j) (by
    unfold z at b
    exact (addr_pair _ _).symm.trans ((show cp (lo (addr (width M A₀ Δ j) n))
      (hi (addr (width M A₀ Δ j) n)) = cp (lo (addr (width M A₀ Δ j) l))
      (hi (addr (width M A₀ Δ j) l)) by rw [g,b]).trans (addr_pair _ _)))⟩

end Joined224
