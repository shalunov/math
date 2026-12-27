import YuOracle

/-! Effective filtering on the oracle itself. No jump or mass oracle enters
the filter. The e-th program is read on input e+1. Every retained horizon
has cost at most 2^(-e-2), regardless of what the program does later. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

open Computes
variable {o a b c d : Fn M} {P : N M → Prop}

def sample (w : N M) := tape (fun i => look w i)
theorem sample_bit (w i : N M) : bit (sample w) i = bool (look w i) :=
  (show Inside (fun i => look w i) from graph_exists (by fw)).bit_tape i
theorem sample_mem (w : N M) : InCyl (sample w) w := fun i _ => sample_bit w i

theorem level_iff (n w : N M) : Level n w ↔ w = Cyl (sample w) n := by
  constructor
  · rintro ⟨a,rfl⟩
    exact cyl_eq (agreeCyl (sample_mem _))
  exact fun e => ⟨_,e⟩

theorem samplePC (w : Computes o a) (t : Computes o b) :
    Computes o (fun i => bit (sample (a i)) (b i)) :=
  (w.look t).bool.cong fun _ => (sample_bit _ _).symm

theorem sampleD (w : Num A i) : RV A (fun z => sample (i z)) := by
  apply FnV.tape
  exact w.up.look (Num.norm (V.last _))

theorem levelPC (n : Computes o a) (w : Computes o b) :
    Check o (fun i => Level (a i) (b i)) := by
  have p := Computes.tab (r:=fun i => bit (sample (b i))) n
    (samplePC (w.ap ident.left) ident.right)
  exact (Check.eq w p).congr fun _ => (level_iff _ _).symm

theorem inCylPC (w : Computes o a) (v : Computes o b) :
    Check o (fun i => InCyl (sample (a i)) (b i)) :=
  checkEvery (T:=fun i j => bit (sample (a i)) j = bool (look (b i) j))
    (Check.eq (samplePC (w.ap ident.left) ident.right) ((v.ap ident.left).look ident.right).bool)
    v.left

theorem slice_iff {P : Real M → Prop} {n : N M} (l : Local n P) (w : N M) :
    slice P n w ↔ Level n w ∧ P (sample w) := by
  constructor
  · rintro ⟨r,rfl,h⟩
    exact ⟨⟨_,rfl⟩,l _ _ (agreeCyl (sample_mem _)) h⟩
  exact fun h => ⟨_,(level_iff _ _).mp h.1,h.2⟩

theorem check_real (h : Check o P) :
    ∃ U : Real M, Computes o (bit U) ∧ ∀ i : N M, M.mem i.v U.v ↔ P i := by
  have e := h.choose (kon 1) (kon 0)
  refine ⟨_,e.bool.cong (fun i => (e.1.bit_tape i).symm),fun i => ?_⟩
  rw [← bit_one,e.1.bit_tape]
  by_cases g : P i <;> simp [g,Ne.symm nz]

namespace Oracle
variable {X : Real M}

theorem seenPC (e : Computes (bit X) a) (j : Computes (bit X) b)
    (n : Computes (bit X) c) (w : Computes (bit X) d) :
    Check (bit X) (fun i => Seen X (a i) (b i) (c i) (sample (d i))) := by
  have v := outputPC (e.ap ident.left) (j.ap ident.left) ident.right
  apply checkSome (T:=fun i t => lo (output X (a i) (b i) t) = 1 ∧
    lo (hi (output X (a i) (b i) t)) ≤ c i ∧
    InCyl (sample (d i)) (hi (output X (a i) (b i) t))) _ n
  exact (Check.eq v.left (kon 1)).both ((Check.le v.right.left (n.ap ident.left)).both
    (inCylPC (w.ap ident.left) v.right))

def population (x : Real M) (e n : N M) := size (Seen x e (S e) n) n
def Affordable (x : Real M) (e n : N M) :=
  stretch (population x e n) (S (S e)) ≤ pow n

theorem popPC (e : Computes (bit X) a) (n : Computes (bit X) b) :
    Computes (bit X) (fun i => population X (a i) (b i)) := by
  apply countLevelPC (T:=fun i => slice (Seen X (a i) (S (a i)) (b i)) (b i)) _ n
    (fun _ _ ⟨r,h,_⟩ => ⟨r,h⟩)
  have u := e.ap ident.left
  have v := n.ap ident.left
  exact ((levelPC v ident.right).both (seenPC u u.succ v ident.right)).congr
    fun _ => (slice_iff (seenL _ _ _ _) _).symm

theorem affordablePC (e : Computes (bit X) a) (n : Computes (bit X) b) :
    Check (bit X) (fun i => Affordable X (a i) (b i)) :=
  Check.le (shiftPC (popPC e n) e.succ.succ) (shiftPC (kon 1) n)

theorem affordableD (x : Real M) (e : Num A i) (n : Num A j) :
    D A (fun z => Affordable x (i z) (j z)) := by
  have t := affordablePC (X:=x) ident.left ident.right
  simpa only [lo_cp,hi_cp] using t.localPred (e.cp n)

def Kept (x : Real M) (w : N M) :=
  ∃ e, e < lo w ∧ Affordable x e (lo w) ∧ Seen x e (S e) (lo w) (sample w)

theorem keptPC (x : Real M) : Check (bit x) (Kept x) := by
  apply checkSome (T:=fun w e => Affordable x e (lo w) ∧
    Seen x e (S e) (lo w) (sample w)) _ ident.left
  exact (affordablePC ident.right ident.left.left).both
    (seenPC ident.right ident.right.succ ident.left.left ident.left)

def Bank (x U : Real M) := ∀ w, Mark U 0 w ↔ Kept x w

theorem make_bank (x : Real M) : ∃ U : Real M, TLe U x ∧ Bank x U := by
  obtain ⟨U,h,t⟩ := check_real ((keptPC x).pre ident.right)
  exact ⟨U,h,fun w => (t (cp 0 w)).trans (by rw [hi_cp])⟩

theorem bank_exact {x U : Real M} (h : Bank x U) (r : Real M) :
    OpenAt U 0 r ↔ ∃ e n, e < n ∧ Affordable x e n ∧ Seen x e (S e) n r := by
  constructor
  · rintro ⟨w,a,t⟩
    obtain ⟨e,u,b,v⟩ := (h w).mp a
    exact ⟨e,_,u,b,seenL _ _ _ _ _ r ((sample_mem w).same t) v⟩
  rintro ⟨e,n,l,b,v⟩
  refine ⟨Cyl r n,(h _).mpr ⟨e,?_,?_,?_⟩,own _ _⟩
  · rwa [Cyl,lo_tab]
  · rwa [Cyl,lo_tab]
  rw [Cyl,lo_tab]
  exact seenL _ _ _ _ _ _ (agreeCyl (sample_mem (Cyl r n))) v

theorem avoided {x U r : Real M} (h : Bank x U) (p : ¬ OpenAt U 0 r) :
    Random x r := by
  intro e te
  refine ⟨S e,fun v => p ((bank_exact h r).mpr ?_)⟩
  obtain ⟨n,s⟩ := (seen_iff _ _ _ _).mp v
  exact ⟨e,plus n (S e),tll (next e) (leQ _ _),te _ _,seen_mono (leP _ _) s⟩

end Oracle
end IU8114
