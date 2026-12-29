import RR.ModelPanels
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

variable {U : Real M → Prop}

def discarded (P : N M → Real M → Prop) (x : Real M) := ∃ n, P n x
def nested (P : N M → Real M → Prop) := ∀ {i j}, i ≤ j → ∀ x, P i x → P j x

theorem discardedR (d : ChoiceDef M P) : Region M (discarded P) := by
  intro Γ A X x
  apply D.exN
  exact d (Num.norm (V.last A)) x.up

theorem crowd_limit (d : ChoiceDef M P) (l : nested P) (r : Rays M) (m : N M)
    (h : crowd r m (discarded P) x) : ∃ n, crowd r m (P n) x := by
  let R := fun i n => discarded P (r.act i x) → P n (r.act i x)
  have t : SeqDef M R := by
    intro Γ A I J i j
    let y := r.actD i (RV.const x)
    exact (discardedR d y).imp (d j y)
  have v (i : N M) (_ : i < eight m) : ∃ n, R i n := by
    by_cases q : discarded P (r.act i x)
    · obtain ⟨n,g⟩ := q
      exact ⟨n,fun _ => g⟩
    exact ⟨0,fun b => (q b).elim⟩
  obtain ⟨w,u⟩ := Consumer.finite_witness t _ v
  obtain ⟨n,b⟩ := finite_bound (look_in w) (eight m)
  exact ⟨n,tll h (tally_mono (fun i => discardedR d (r.actD i (RV.const x)))
    (fun i => d (Num.const n) (r.actD i (RV.const x)))
    (fun i g s => l (b i g) _ (u i g s)))⟩

theorem spill_limit (d : ChoiceDef M P) (l : nested P)
    (h : spill m k (discarded P) x) : ∃ n, spill m k (P n) x := by
  rcases h with h|h|⟨i,v,h⟩
  · obtain ⟨n,z⟩ := crowd_limit d l _ _ h
    exact ⟨n,.inl z⟩
  · obtain ⟨n,z⟩ := crowd_limit d l _ _ h
    exact ⟨n,.inr (.inl z)⟩
  obtain ⟨n,z⟩ := crowd_limit d l _ _ h
  exact ⟨n,.inr (.inr ⟨i,v,z⟩)⟩

variable (m k : N M) (E : Real M) (b : N M)

def residue (x : Real M) := ¬discarded (gone m k E b) x
theorem residueR : Region M (residue m k E b) := fun x => (discardedR (goneD m k E b) x).neg

theorem residue_safe (x : Real M) (a : residue m k E b x) : ¬OpenAt E b x := by
  intro h
  obtain ⟨n,t⟩ := (covered E x b).mp h
  exact a ⟨S n,(goneS m k E b n x).mpr (.inl t)⟩

theorem residue_stable (x : Real M) (a : residue m k E b x) :
    ¬ spill m k (discarded (gone m k E b)) x := by
  intro h
  obtain ⟨n,v⟩ := spill_limit (goneD m k E b) (fun l => gone_mono m k E b l) h
  exact a ⟨S n,(goneS m k E b n x).mpr (.inr v)⟩

theorem no_crowd {r : Rays M} {l : N M} (h : ¬ crowd r l (discarded (gone m k E b)) x) :
    tally (Path.misses (residue m k E b) r.act x) (eight l) ≤ l := by
  have e : Path.misses (residue m k E b) r.act x =
      (fun i => discarded (gone m k E b) (r.act i x)) := by
    funext i; apply propext; exact not_not
  rw [e]
  exact (total _ _).resolve_right h

/-- The actual common domain, including the second endpoint of the
auxiliary transport. This theorem alone carries no size assertion. -/
theorem residue_clean (p : 0 < m) (q : 0 < k) :
    Clean (moves p q) (residue m k E b) := by
  refine ⟨residueR _ _ _ _,⟨?_,?_⟩,?_⟩
  · intro x a
    exact no_crowd m k E b (r:=north M) (l:=k) (x:=x)
      (fun h => residue_stable m k E b x a (.inr (.inl h)))
  · intro s u y t
    apply no_crowd m k E b (r:=north M) (l:=k) (x:=y)
    intro h
    apply residue_stable m k E b ((west M).act s y) t
    exact .inr (.inr ⟨s,u,by rw [Rays.roundtrip]; exact h⟩)
  intro x a
  exact no_crowd m k E b (r:=west M) (l:=m) (x:=x)
    (fun h => residue_stable m k E b x a (.inl h))

end Shift
end Lottery
end Listing
end RR.Internal
