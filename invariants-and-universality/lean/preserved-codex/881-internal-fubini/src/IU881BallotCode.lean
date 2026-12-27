import IU881Vote
/-! A finite check of the dyadic comparison. Its witness is an
internal table of a finite injection, with an explicit bound. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

def rebuild (w n : N M) := tab n (fun j => bool (look w j))

theorem rebuild_eq (w n : N M) : rebuild w n = Cyl (unword w) n := by
  have h : Inside (fun i => look w i) := graph_exists (by fw)
  exact congrArg (tab n) (funext fun j => (h.bit_tape j).symm)

theorem rebuild_cyl (x : Real M) (e : m ≤ n) : rebuild (Cyl x n) m = Cyl x m := by
  rw [rebuild_eq]
  exact (cyl_eq ((agreeCyl (unword_cyl (Cyl x n))).mono e)).symm

theorem is_level (w n : N M) : w = rebuild w n ↔ Level n w :=
  ⟨fun e => ⟨_,e.trans (rebuild_eq _ _)⟩,fun ⟨x,e⟩ => by rw [e,rebuild_cyl _ (refl _)]⟩

def refused (G : Fn M) (t m i b n w : N M) :=
  w = rebuild w n ∧ Mask t (rebuild w m) ∧
    ∀ j, j < S n → ¬ G (cp i (rebuild w j)) = S b

theorem refused_iff (G : Fn M) (t i b w : N M) (e : m ≤ n) :
    refused G t m i b n w ↔ slice (ballot G t m i b n) n w := by
  unfold refused
  rw [is_level]
  constructor
  · rintro ⟨⟨x,rfl⟩,r,g⟩
    rw [rebuild_cyl _ e] at r
    refine ⟨x,rfl,r,?_⟩
    rintro ⟨j,l,v⟩
    apply g j (ltS.mpr l); rw [rebuild_cyl _ l]; exact v
  rintro ⟨x,rfl,h,u⟩
  rw [rebuild_cyl _ e]
  refine ⟨⟨x,rfl⟩,h,fun j l a => u ⟨j,ltS.mp l,?_⟩⟩
  rw [rebuild_cyl _ (ltS.mp l)] at a; exact a

def rawSlot (G : Fn M) (k t m i b n u : N M) :=
  u = cp (lo u) (hi u) ∧ refused G t m i b n (lo u) ∧ hi u = rebuild (hi u) k

def cap (n k : N M) := S (cp (tab n (fun _ => 1)) (tab k (fun _ => 1)))

theorem slot_eq (G : Fn M) (k t i b u : N M) (e : m ≤ n) :
    rawSlot G k t m i b n u ↔ Copies (slice (ballot G t m i b n) n) k u := by
  unfold rawSlot
  rw [refused_iff _ _ _ _ _ e,is_level]
  refine ⟨fun h => ⟨_,_,h⟩,?_⟩
  rintro ⟨w,v,rfl,r,z⟩; rw [lo_cp,hi_cp]; exact ⟨rfl,r,z⟩

theorem cap_slot {P : Real M → Prop} (e : Copies (slice P n) k l) : l < cap n k := by
  obtain ⟨w,v,rfl,⟨x,rfl,_⟩,y,rfl⟩ := e
  exact ltS.mpr (cp_mono (cp_mono (refl _) (stack_bound x n))
    (cp_mono (refl _) (stack_bound y k)))

def checks (G : Fn M) (k t m i b n w : N M) :=
  ¬ n < m ∧ ∀ u, u < cap n k → rawSlot G k t m i b n u →
    look w u = rebuild (look w u) n ∧
    ∀ v, v < cap n k → rawSlot G k t m i b n v → look w u = look w v → u = v

theorem checks_iff (a : Inside G) (k t m i b n : N M) :
    (∃ w, checks G k t m i b n w) ↔ resultFits G k t m i b n := by
  have r := @ballotR _ G a t m i b n
  have z := embeds_iff
    (copy_count (slice_local r n) (size_card r n) k) (level_count n)
  constructor
  · rintro ⟨w,e,h⟩
    have d := (split_lt _ _).resolve_left e
    have q : Inside (fun i => look w i) := graph_exists (by fw)
    obtain ⟨T,v⟩ := q.repr
    refine ⟨d,z.mp ⟨T,?_⟩⟩
    rw [← v]
    have g := fun u p => h u (cap_slot p) ((slot_eq G k t i b u d).mpr p)
    exact ⟨fun u p => (is_level _ _).mp (g u p).1,fun u v p q =>
      (g u p).2 v (cap_slot q) ((slot_eq _ _ _ _ _ _ d).mpr q)⟩
  rintro ⟨d,p⟩
  obtain ⟨T,v,u⟩ := z.mpr p
  refine ⟨tab (cap n k) (val M T),nlt d,fun x l s => ?_⟩
  have q := (slot_eq _ _ _ _ _ _ d).mp s
  rw [look_tab (fnVal M T) l]
  refine ⟨(is_level _ _).mpr (v x q),fun y j w => ?_⟩
  rw [look_tab (fnVal M T) j]
  exact u x y q ((slot_eq _ _ _ _ _ _ d).mp w)

end IU881.Freeze
