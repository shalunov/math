import IU8111Names
import IU8111Exhaustion

/-! Exact dyadic brackets for the open's mass, without any condition
of attaining an endpoint at a finite stage. The only case requiring
a change of name is an exact dyadic value. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}

variable {U W b : Real M} {k a : N M}

/-- Lower endpoint via comparison with all dyadic upper bounds. -/
def FloorAt (U : Real M) (k a : N M) :=
  ∀ j d, Cap U j d → stretch a j ≤ stretch d k

def ComputableMass (b U : Real M) :=
  ∃ d : Fn M, Computes (bit b) d ∧ ∀ i, FloorAt U i (d i) ∧ Cap U i (S (d i))

theorem reaches_floor {n : N M} (v : Reaches U 0 k a n) : FloorAt U k a := by
  intro j d h
  apply cancel_stretch (n:=n)
  rw [stretch_swap,stretch_swap d]
  apply ll (stretch_mono j v)
  rw [stretch_swap]
  exact stretch_mono k (h n)

theorem floor_hit (h : ¬Cap U k a) : ∃ n, Reaches U 0 k a n := by
  obtain ⟨n,r⟩ := Classical.not_forall.mp h
  exact ⟨n,le_of_lt ((total _ _).resolve_left r)⟩

theorem refine_exact (l : FloorAt U k a) (u : Cap U k a) (j : N M) :
    FloorAt U (plus k j) (stretch a j) ∧ Cap U (plus k j) (stretch a j) := by
  constructor
  · intro n d e
    rw [stretch_swap,stretch_assoc]
    exact stretch_mono j (l _ _ e)
  intro n
  rw [stretch_swap,stretch_assoc]
  exact stretch_mono j (u n)

theorem prev_digit (l : FloorAt U k a) (u : Cap U k a) : Digit U k (pred a) := by
  rcases casesN a with rfl|⟨j,rfl⟩
  · rw [pred0]
    exact ⟨⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩,
      fun n => ll (u n) (stretch_mono n (zle _))⟩
  rw [pred_s]
  exact ⟨floor_hit (fun t => nlt (cancel_stretch (l k j t)) (next _)),u⟩

theorem cut_plus (k j : N M) : cut (plus k j) k = j := by
  apply D.ind (r:=fun i => cut (plus i j) i = j) _ _ _ k
  · let n := Num.norm (V.root M)
    exact ((n.add (Num.const j)).cut n).eq (Num.const j)
  · rw [cut0,zp]
  intro i h
  rw [sp,cutss,h]

theorem dyadic_named (b : Real M) (l : FloorAt U k a) (u : Cap U k a) :
    Named b U := by
  have h : Inside (digit U) :=
    graph_exists (digitNum (RV.const U) (Num.norm (V.root M)))
  let t := tab k (digit U)
  open Computes in
    have c : Computes (bit b) (fun i => if i < k then look t i
        else pred (stretch a (cut i k))) :=
      ident.iflt (kon k) ((kon t).look ident)
        (shiftPC (kon a) (ident.cut (kon k))).prev
    refine ⟨_,c,fun i => ?_⟩
    split
    next e => rw [show look t i = digit U i from look_tab h e]; exact digit_spec _ _
    next e =>
      obtain ⟨j,rfl⟩ := apart ((total k i).resolve_right e)
      rw [cut_plus]
      exact prev_digit (refine_exact l u j).1 (refine_exact l u j).2

theorem mass_iff (b U : Real M) : Named b U ↔ ComputableMass b U := by
  constructor
  · rintro ⟨d,c,e⟩
    refine ⟨d,c,fun i => ?_⟩
    obtain ⟨⟨n,r⟩,t⟩ := e i
    exact ⟨reaches_floor r,t⟩
  rintro ⟨d,c,e⟩
  by_cases h : ∃ i, Cap U i (d i)
  · obtain ⟨i,l⟩ := h
    exact dyadic_named b (e i).1 l
  exact ⟨d,c,fun i => ⟨floor_hit (fun r => h ⟨i,r⟩),(e i).2⟩⟩

theorem mass_congr (e : ∀ x, OpenAt W 0 x ↔ OpenAt U 0 x) (h : ComputableMass b U) :
    ComputableMass b W := by
  obtain ⟨d,c,l⟩ := h
  exact ⟨d,c,fun i => ⟨fun j y t =>
    (l i).1 j y (cap_mono (fun x => (e x).mpr) t),cap_mono (fun x => (e x).mp) (l i).2⟩⟩

/-- The admissible-cover cut in extensional form: the enumeration
and the mass program need not access the particular name U. -/
def Content (M : Model.{u}) (F : M.obj) (b : Real M) :=
  Less (M:=M) (fun k a => ∃ U : Real M, Covers M F b U ∧ Enumerates b U ∧
    ComputableMass b U ∧ Cap U k a)

theorem content_iff (F : M.obj) (b : Real M) (k a : N M) :
    Content M F b k a ↔ Sb M F b k a := by
  constructor
  · rintro ⟨i,z,l,U,h,e,r,u⟩
    obtain ⟨W,w,s⟩ := enumerates_ce e
    exact ⟨i,z,l,W,fun x p => (s x).mpr (h x p),
      ⟨w,(mass_iff _ _).mpr (mass_congr s r)⟩,cap_mono (fun x => (s x).mp) u⟩
  rintro ⟨i,z,l,U,h,⟨e,r⟩,u⟩
  exact ⟨i,z,l,U,h,ce_enumerates e,(mass_iff _ _).mp r,u⟩

end IU8111
