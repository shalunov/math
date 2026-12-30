import FirstJump.Internal.Shifted.Graph
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Listing.Lottery.Shift.Energy

def idx (i w : N M) := cp (offset i (lo w)) (hi w)

theorem idxD (u : Num A i) (p : Num A j) : Num A (fun z => idx (i z) (j z)) := by
  have d : Computes (Listing.Null M) (fun z => idx (lo z) (hi z)) :=
    (comparePC ident.left (kon 1) (kon 1) ident.right.left).pair ident.right.right
  simpa only [lo_cp,hi_cp] using (FnV.fixed d.1).call (u.cp p)

/-- A finite collection of true strict inequalities is witnessed by a
bounded part of the name. The bound is internal even for nonstandard n. -/
theorem positive_decode (p : Coordinates B) (q : Valid B r a) (n : N M) :
    ∃ k, ∀ T r' a', Coordinates T → Valid T r' a' → Agree a a' k → Refines n B T := by
  let P := fun i w => bit a (idx i w) = 1
  let g := fun i => idx i (minim (P i))
  have d : Inside g := by
    let z := Num.norm (V.root M)
    apply graph_exists
    apply idxD z
    apply minD
    exact (bitD (RV.const a) (idxD z.up (Num.norm (V.last _)))).eq (Num.const 1)
  obtain ⟨k,t⟩ := finite_bound d n
  refine ⟨S k,fun T r' a' u h e i l y => (valid_read u h i).mpr ?_⟩
  have d₀ : LocalPred M (P i) := by
    intro Γ A z w
    exact (bitD (RV.const a) (idxD (Num.const _) w)).eq (Num.const _)
  exact ⟨minim (P i),(e (g i) (ltS.mpr (t _ l))).symm.trans
    (min_spec d₀ ((valid_read p q _).mp y)).1⟩

theorem decode_continuous (p : Coordinates B) (b s : Real M) (n : N M) :
    ∃ k, ∀ b' T t, Coordinates T → Agree (present b B s) (present b' T t) k →
      Agree b b' n ∧ Refines n B T := by
  obtain ⟨l,h⟩ := positive_decode p (canonical_valid p s) n
  refine ⟨ev (plus n (ev l)),fun b' T t q d => ?_⟩
  obtain ⟨a,c⟩ := agree_parts d
  exact ⟨a.mono (leP _ _),h T t _ q (canonical_valid q t)
    (agree_parts (c.mono (leQ _ _))).2⟩

variable {P : Real M → Prop} {f : Real M → Real M} {x₀ u : Real M} {j₀ : N M}

theorem selected_closed (v : Selected P f) (p : Coordinates B)
    (l : f x₀ = present b B s) (h : ¬K b (Names B) m) :
    ∃ k, ∀ y b' T t m', Coordinates T → f y = present b' T t →
      Agree x₀ y k → Agree m m' k → ¬K b' (Names T) m' := by
  obtain ⟨n,q⟩ := closed_graph h
  obtain ⟨k,a⟩ := decode_continuous p b s n
  refine ⟨plus k n,fun y b' T t m' d e r w => ?_⟩
  have z := v.continuous (r.mono (leP _ _))
  rw [l,e] at z
  exact q _ _ _ (a _ _ _ d z).1 (a _ _ _ d z).2 (w.mono (leQ _ _))

theorem selected_open (v : Selected P f) (p : Coordinates B)
    (l : f x₀ = present b B t) (h : Raw b B m u j₀ n s) :
    ∃ k, ∀ y b' T t' m' u' s', Coordinates T → f y = present b' T t' →
      Agree x₀ y k → Agree m m' k → Agree u u' k → Agree s s' k → Raw b' T m' u' j₀ n s' := by
  obtain ⟨a,q⟩ := raw_open p h
  obtain ⟨k,g⟩ := decode_continuous p b t a
  refine ⟨plus k a,fun y b' T t' m' u' s' d e r w i j => ?_⟩
  have z := v.continuous (r.mono (leP _ _))
  rw [l,e] at z
  exact q _ _ _ _ _ d (g _ _ _ d z).1 (g _ _ _ d z).2
    (w.mono (leQ _ _)) (i.mono (leQ _ _)) (j.mono (leQ _ _))

end FirstJump.Internal.Shifted
