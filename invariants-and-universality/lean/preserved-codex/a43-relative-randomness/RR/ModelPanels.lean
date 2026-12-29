import RR.ModelCrowd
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

namespace Lottery
namespace Shift

variable {U : Real M → Prop} {X : Γ → Real M} {I J : Γ → N M}
def panel (t : N M) (x : Real M) := Mask (hi t) (Cyl x (lo t))

theorem panelD : ChoiceDef M panel := fun i x => maskD i.hi (cylD x i.lo)
theorem panelR (t : N M) : Region M (panel t) := fun x => panelD (Num.const _) x
theorem panelL (t : N M) : Local (lo t) (panel t) :=
  fun _ _ v h => by unfold panel at *; rwa [←cyl_eq v]

theorem encode (u : Region M U) (l : Local n U) : ∃ t, ∀ x, panel t x ↔ U x := by
  obtain ⟨t,r⟩ := exact_mask u n
  refine ⟨cp n t,fun x => ?_⟩
  rw [panel,lo_cp,hi_cp,r]
  exact ⟨from_slice l,fun e => ⟨x,rfl,e⟩⟩

variable (m k : N M) (E : Real M) (b : N M)

def extendAt (i t : N M) (x : Real M) :=
  stage E b i x ∨ spill m k (panel t) x

theorem extendD (i : Num A I) (j : Num A J) (x : RV A X) :
    D A (fun z => extendAt m k E b (I z) (J z) (X z)) :=
  (stageD (RV.const _) (Num.const _) i x).or (spillD _ _ panelD j x)

theorem extendL (i t : N M) : ∃ n, Local n (extendAt m k E b i t) := by
  obtain ⟨n,l⟩ := spill_local m k (panelR t) (panelL t)
  exact ⟨plus i n,fun a c v =>
    Or.imp (stageL E b i _ _ (v.mono (leP _ _))) (l _ _ (v.mono (leQ _ _)))⟩

def cert (i t v : N M) := ∀ x, panel v x ↔ extendAt m k E b i t x
theorem certD {K : Γ → N M} (i : Num A I) (j : Num A J) (l : Num A K) :
    D A (fun z => cert m k E b (I z) (J z) (K z)) := by
  apply allR
  let x := RV.view (V.last A)
  exact (panelD l.up x).iff (extendD m k E b i.up j.up x)

def advance (i t : N M) := minim (cert m k E b i t)
theorem advanceStep : Step (advance m k E b) := by
  intro Γ A I J i j
  apply minD (P:=fun z => cert m k E b (I z) (J z))
  exact certD m k E b i.up j.up (Num.norm (V.last A))

theorem advance_spec (i t : N M) : cert m k E b i t (advance m k E b i t) := by
  obtain ⟨l,h⟩ := extendL m k E b i t
  have p : Region M (extendAt m k E b i t) :=
    fun x => extendD m k E b (Num.const _) (Num.const _) x
  exact (min_spec (P:=cert m k E b i t)
    (fun j => certD m k E b (Num.const _) (Num.const _) j) (encode p h)).1

def book (n : N M) := iter (cp 0 0) (advance m k E b) n
def gone (n : N M) := panel (book m k E b n)

theorem bookD (i : Num A I) : Num A (fun z => book m k E b (I z)) :=
  Num.iter (s:=fun _ => advance m k E b) (Num.const _) i
    (advanceStep m k E b (Num.norm (V.last A)).up (Num.norm (V.last A.up)))
theorem goneD : ChoiceDef M (gone m k E b) := fun i x => panelD (bookD m k E b i) x
theorem goneR (n : N M) : Region M (gone m k E b n) := panelR _
theorem goneL (n : N M) : Local (lo (book m k E b n)) (gone m k E b n) := panelL _

theorem gone0 (x : Real M) : ¬gone m k E b 0 x := by
  rw [gone,book,iter_zero _ (advanceStep m k E b),panel,hi_cp]
  exact empty_mask _

theorem goneS (n : N M) (x : Real M) :
    gone m k E b (S n) x ↔ stage E b n x ∨ spill m k (gone m k E b n) x := by
  rw [gone,book,iter_succ _ (advanceStep m k E b)]
  exact advance_spec m k E b _ _ x

theorem gone_next (n : N M) (x : Real M) : gone m k E b n x → gone m k E b (S n) x := by
  apply D.ind (r:=fun i => ∀ x, gone m k E b i x → gone m k E b (S i) x) _
    (fun x u => (gone0 m k E b x u).elim) _ n x
  · apply allR
    let i := (Num.norm (V.root M)).up
    let y := RV.view (V.last (base M))
    exact (goneD m k E b i y).imp (goneD m k E b i.s y)
  intro i ih y t
  rw [goneS] at t ⊢
  exact t.imp (stage_mono (.inr (next _)) _)
    (spill_mono _ _ (goneR _ _ _ _ _) (goneR _ _ _ _ _) ih y)

theorem gone_mono (l : i ≤ j) (x : Real M) : gone m k E b i x → gone m k E b j x := by
  obtain ⟨n,rfl⟩ := apart l
  apply D.ind (r:=fun z => gone m k E b i x → gone m k E b (plus i z) x) _ _ _ n
  · exact (goneR m k E b i (RV.const _)).imp
      (goneD m k E b ((Num.const _).add (Num.norm (V.root _))) (RV.const _))
  · rw [p0]; exact id
  · intro t h g
    rw [ps]
    exact gone_next m k E b _ x (h g)

end Shift
end Lottery
end Listing
end RR.Internal
