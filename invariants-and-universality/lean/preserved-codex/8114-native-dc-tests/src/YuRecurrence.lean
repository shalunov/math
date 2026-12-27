import YuRates

/-! Relative Martin-Löf tests on the native oracle-reduction graph. A
total relative enumerator reads a level and a trial number. Output zero is
silent, and cp 1 w emits w. Membership in the open code need not be decidable.
The fair bound is for the full set of emitted cylinders up to each depth,
without any running-time cutoff. -/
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

def Enumerates (h : Fn M) (W : Real M) :=
  ∀ j w, Mark W j w ↔ ∃ t, h (cp j t) = cp 1 w

def Budget (W : Real M) := ∀ j n, stretch (charge W j n) (S j) ≤ pow n
def MartinLof (x r : Real M) :=
  ∀ (h : Fn M) (W : Real M), Computes (bit x) h → Enumerates h W →
    Budget W → ∃ j, ¬ OpenAt W j r

theorem represents {h : Fn M} (a : Inside h) : ∃ W, Enumerates h W := by
  apply mark_set (fun j w => ∃ t, h (cp j t) = cp 1 w)
  apply D.exN
  let z := (Num.norm (V.root M)).up
  exact ((FnV.fixed a).call (z.lo.cp (Num.norm (V.last _)))).eq ((Num.const _).cp z.hi)

namespace Exit
open Computes
variable {X U W r : Real M} {a b c : Fn M} {k d : N M}

theorem badPC (u : TLe U X) (w : Computes (bit X) a) (s : Computes (bit X) b)
    (n : Computes (bit X) c) :
    Check (bit X) (fun i => Bad U (tail (sample (a i)) (b i)) (c i)) := by
  have t : Computes (bit X) (fun i => bit (tail (sample (a (lo i))) (b (lo i))) (hi i)) :=
    (samplePC (w.ap ident.left) ((s.ap ident.left).add ident.right)).cong
      fun _ => (tail_bit _ _ _).symm
  have q := Computes.tab (r:=fun i => bit (tail (sample (a i)) (b i))) n t
  exact (Check.eq (Computes.ap u ((kon 0).pair q)) (kon 1)).congr fun _ => bit_one

theorem failsPC (u : TLe U X) (w : Computes (bit X) a) (s : Computes (bit X) b)
    (n : Computes (bit X) c) :
    Check (bit X) (fun i => Fails U (tail (sample (a i)) (b i)) (c i)) :=
  (badPC u w s n).both
    (checkEvery (T:=fun i j => ¬ Bad U (tail (sample (a i)) (b i)) j)
      (badPC u (w.ap ident.left) (s.ap ident.left) ident.right).neg n)

theorem trailPC (u : TLe U X) (w : Computes (bit X) a) (t : Computes (bit X) b)
    (n : Computes (bit X) c) :
    Check (bit X) (fun i => Trail U (sample (a i)) (b i) (c i)) := by
  have p := (t.ap ident.left).look ident.right
  apply (Check.eq (t.look (kon 0)).left (kon 0)).both
  apply checkEvery (T:=fun i j => Pass U (sample (a i)) (b i) j) _ n
  exact (Check.eq ((t.ap ident.left).look ident.right.succ).left
    (p.left.add p.right)).both (failsPC u (w.ap ident.left) p.left p.right)

def trials (d j : N M) := stretch (S j) d
def valid (U : Real M) (d j t : N M) :=
  Trail U (sample (hi t)) (lo t) (trials d j) ∧ start (lo t) (trials d j) = lo (hi t)
def stream (U : Real M) (d p : N M) :=
  if valid U d (lo p) (hi p) then cp 1 (hi (hi p)) else 0

theorem streamPC (u : TLe U X) (d : N M) : Computes (bit X) (stream U d) := by
  have n := shiftPC (o:=bit X) ident.left.succ (kon d)
  exact ((trailPC u ident.right.right ident.right.left n).both
    (Check.eq (ident.right.left.look n).left ident.right.right.left)).choose
    ((kon 1).pair ident.right.right) (kon 0)

theorem printed_word (v : Enumerates (stream U d) W) (j w : N M) :
    Mark W j w ↔ Ends U (trials d j) (lo w) (sample w) := by
  rw [v]
  constructor
  · rintro ⟨t,h⟩
    simp only [stream,lo_cp,hi_cp] at h
    split at h
    · rename_i p
      have e := (cp_inj h).2
      subst w
      exact ⟨lo t,p⟩
    exact (nz (anti (ll (cpL _ _) (.inl h.symm)) (zle _))).elim
  rintro ⟨t,g,z⟩
  refine ⟨cp t w,?_⟩
  simp only [stream,valid,lo_cp,hi_cp,g,z,and_self,ite_true]

theorem exact_stage (v : Enumerates (stream U d) W) (j n : N M) (r : Real M) :
    stage W j n r ↔ Hits U (trials d j) n r := by
  constructor
  · rintro ⟨w,l,h,c⟩
    exact ⟨_,l,localization _ _ _ _ _ ((sample_mem w).same c) ((printed_word v _ _).mp h)⟩
  rintro ⟨m,l,h⟩
  refine ⟨Cyl r m,by rwa [Cyl,lo_tab],(printed_word v _ _).mpr ?_,own _ _⟩
  rw [Cyl,lo_tab]
  exact localization _ _ _ r _ (agreeCyl (sample_mem (Cyl r m))) h

theorem concatenation_test (u : TLe U X) (l : k < pow d) (h : Cap U d k) :
    ∃ W, Computes (bit X) (stream U d) ∧ Enumerates (stream U d) W ∧
      (∀ j n r, stage W j n r ↔ Hits U (trials d j) n r) ∧ Budget W ∧
      ∀ r, (∀ m, ¬ClosedBody U (tail r m)) → AllOpen W r := by
  obtain ⟨W,v⟩ := represents (streamPC u d).1
  refine ⟨W,streamPC u d,v,exact_stage v,fun j n => ?_,fun r p j => ?_⟩
  · change stretch (size (stage W j n) n) (S j) ≤ pow n
    rw [show stage W j n = Hits U (trials d j) n from
      funext fun r => propext (exact_stage v j n r)]
    exact block_budget (uniform_of_gap l h) _ _
  obtain ⟨m,e⟩ := misses p (trials d j)
  exact stage_open r ((exact_stage v j m r).mpr ⟨m,refl _,e⟩)

theorem positive_closed_recurrence (u : TLe U X) (l : k < pow d)
    (h : Cap U d k) (z : MartinLof X r) :
    ∃ m, ClosedBody U (tail r m) := by
  obtain ⟨W,c,e,_,b,q⟩ := concatenation_test u l h
  obtain ⟨j,y⟩ := z _ W c e b
  exact Classical.byContradiction fun t => y (q r (fun i a => t ⟨i,a⟩) j)

/-- The supplied graph is the tree of allowed prefixes. Its complement is
read at precisely the canonical names, so the output is literal tree membership. -/
def canon (w : N M) := Cyl (sample w) (lo w)

theorem canonPC (o : Fn M) : Computes o canon :=
  Computes.tab (r:=fun w => bit (sample w)) ident.left (samplePC ident.left ident.right)

def treeOpen (T : Real M) := tape (fun i => if bit T (canon (hi i)) = 0 then 1 else 0)

theorem treeOpenPC {T : Real M} (u : TLe T X) : TLe (treeOpen T) X := by
  have h := (Computes.ap u ((canonPC _).ap ident.right)).ifz (kon 1) (kon 0)
  exact h.bool.cong fun i => (h.1.bit_tape i).symm

theorem tree_word (T : Real M) (w : N M) :
    Mark (treeOpen T) 0 w ↔ bit T (canon w) = 0 := by
  have h := (Computes.ap (TLe.refl T) ((canonPC _).ap ident.right)).ifz (kon 1) (kon 0)
  unfold Mark treeOpen
  rw [← bit_one,h.1.bit_tape,hi_cp]
  by_cases p : bit T (canon w) = 0 <;> simp [p,Ne.symm nz]

theorem canon_cyl (r : Real M) (n : N M) : canon (Cyl r n) = Cyl r n := by
  have h := (level_iff n (Cyl r n)).mp ⟨r,rfl⟩
  unfold canon
  rw [show lo (Cyl r n) = n from lo_tab _ _]
  exact h.symm

theorem outside (T r : Real M) :
    OpenAt (treeOpen T) 0 r ↔ ∃ n, bit T (Cyl r n) = 0 := by
  constructor
  · rintro ⟨w,m,c⟩
    exact ⟨lo w,by rw [← cyl_eq ((sample_mem w).same c)]; exact (tree_word _ _).mp m⟩
  rintro ⟨n,d⟩
  exact ⟨Cyl r n,(tree_word T _).mpr (by rwa [canon_cyl]),own _ _⟩

theorem tree_recurrence {T : Real M} (u : TLe T X) (l : k < pow d)
    (h : Cap (treeOpen T) d k) (z : MartinLof X r) :
    ∃ m, ∀ n, bit T (Cyl (tail r m) n) = 1 := by
  obtain ⟨m,e⟩ := positive_closed_recurrence (treeOpenPC u) l h z
  refine ⟨m,fun n => ?_⟩
  have t := mt (tree_word T _).mpr (e n)
  rw [canon_cyl] at t
  unfold bit at *
  split
  · rfl
  exact (t (ite_eq_right ‹_›)).elim

end Exit
end IU8114
