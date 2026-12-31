import LeastPredecessor.Internal.Bridge
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}

theorem massPC (h : Stages y P) (a₀ : Computes (bit y) a) (b₀ : Computes (bit y) b) :
    Computes (bit y) (fun i => size (P (a i) (b i)) (b i)) :=
  sizePC (P:=fun i => P (a i) (b i)) b₀ (fun _ => h.localAt _ _)
    (h.check (a₀.ap ident.left) (b₀.ap ident.left) ident.right)

def meets (P : N M → N M → Real M → Prop) (i k b n : N M) :=
  stretch b n ≤ stretch (size (P i n) n) k

theorem meetsPC (h : Stages y P) (u : Computes (bit y) a) (v : Computes (bit y) b)
    (k : Computes (bit y) c) (g : Computes (bit y) f) :
    Check (bit y) (fun i => meets P (a i) (b i) (c i) (f i)) :=
  Check.le (shiftPC k g) (shiftPC (massPC h u g) v)

def cutoff (P : N M → N M → Real M → Prop) (i k p : N M) :=
  meets P i k (hi p) (lo p) ∧ ¬ ∃ t, meets P i k (S (hi p)) t

theorem cutoff_check (h : Stages y P) (u : Computes (bit y) a) :
    Check (bit (jump y)) (fun i => cutoff P (lo i) (a (lo i)) (hi i)) := by
  have d := meetsPC h ident.left (u.ap ident.left) ident.right.right ident.right.left
  have v := jump_query (X:=y) (P:=fun i t =>
    meets P (lo i) (a (lo i)) (S (hi (hi i))) t)
    (meetsPC h ident.left.left (u.ap ident.left.left) ident.left.right.right.succ ident.right)
  exact (Check.both (Computes.trans (le_jump y) d) v.neg)

theorem meets_iff (h : ∀ j n r, stage U j n r ↔ P j n r) (i k b t : N M) :
    meets P i k b t ↔ Reaches U i k b t := by
  change _ ↔ stretch b t ≤ stretch (size (stage U i t) t) k
  rw [show stage U i t = P i t from funext fun r => propext (h i t r)]
  exact Iff.rfl

theorem near_cutoffs (h : Stages y P) (u : Computes (bit y) a) :
    ∃ f, Computes (bit (jump y)) f ∧ ∀ i t, f i ≤ t →
      stretch (size (fun x => P i t x ∧ ¬P i (f i) x) t) (a i) ≤ pow t := by
  obtain ⟨U,_,_,e⟩ := h.realize
  have all (i : N M) : ∃ p, cutoff P i (a i) p := by
    obtain ⟨n,b,g,t⟩ := near_stage U i (a i)
    exact ⟨cp n b,by simp only [cutoff,lo_cp,hi_cp,meets_iff e]; exact ⟨g,t⟩⟩
  obtain ⟨g,v,w⟩ := choose_check (P:=fun i p => cutoff P i (a i) p) (cutoff_check h u) all
  refine ⟨_,v.left,fun i t l => ?_⟩
  have d := w i
  simp only [cutoff,meets_iff e] at d
  have q := near_tail (show NearStage U i (a i) (lo (g i)) from ⟨_,d⟩) l
  unfold Tail at q
  simpa only [e] using q

def missed (P : N M → N M → Real M → Prop) (f : Fn M) (i t : N M) (z : Real M) :=
  f i ≤ t ∧ P i t z ∧ ¬P i (f i) z

theorem missed_stages (h : Stages y P) (v : Computes (bit (jump y)) f) :
    Stages (jump y) (missed P f) := by
  constructor
  · rintro i t x z e ⟨l,p,n⟩
    exact ⟨l,h.localAt _ _ _ _ e p,fun q => n (h.localAt _ _ _ _ (flip (e.mono l)) q)⟩
  · rintro i s t l x ⟨g,p,n⟩
    exact ⟨ll g l,h.grow _ _ _ l _ p,n⟩
  have g : Stages (jump y) P := ⟨h.localAt,h.grow,Computes.trans (le_jump y) h.program⟩
  exact (Check.le (v.ap ident.left) ident.right.left).both
    (g.program.both (g.check ident.left (v.ap ident.left) ident.right.right).neg)

theorem small_misses (h : Stages y P) :
    ∃ f, Computes (bit (jump y)) f ∧ ∀ i t, stretch (size (missed P f i t) t) i ≤ pow t := by
  obtain ⟨f,v,g⟩ := near_cutoffs h ident
  refine ⟨f,v,fun i t => ?_⟩
  by_cases l : f i ≤ t
  · unfold missed
    simpa only [l,true_and] using g i t l
  have eq : size (missed P f i t) t = 0 :=
    (Card.zero (P:=slice (missed P f i t) t) (fun _ ⟨_,_,r⟩ => l r.1)).value
  rw [eq,zero_stretch]
  exact zle _


def totalTail (P : N M → N M → Real M → Prop) (l t : N M) (z : Real M) :=
  ∃ i, i < t ∧ P (plus (S l) (S i)) t z

theorem totalTail_stages (g : Stages y P) : Stages y (totalTail P) := by
  constructor
  · rintro l t x y h ⟨i,u,v⟩
    exact ⟨i,u,g.localAt _ _ _ _ h v⟩
  · rintro l s t h x ⟨i,u,v⟩
    exact ⟨i,tll u h,g.grow _ _ _ h _ v⟩
  unfold totalTail
  apply checkSome _ ident.right.left
  exact g.check (ident.left.left.succ.add ident.right.succ)
    ident.left.right.left ident.left.right.right

theorem totalTail_price (g : Stages y P)
    (h : ∀ i t, stretch (size (P i t) t) i ≤ pow t) (l t : N M) :
    stretch (size (totalTail P l t) t) (S l) ≤ pow t :=
  weighted_union (P:=fun i => P (plus (S l) (S i)) t)
    (fun _ => g.localAt _ _)
    (g.check ((kon (S l)).add ident.left.succ) (kon t) ident.right)
    (fun _ => h _ _) t

theorem summable (g : Stages y P) (h : ∀ i t, stretch (size (P i t) t) i ≤ pow t)
    (rnd : MartinLof y s) : ∃ l, ∀ i, l ≤ i → ∀ t, ¬P i t s := by
  obtain ⟨l,u⟩ := (totalTail_stages g).pass (totalTail_price g h) rnd
  refine ⟨S (S l),fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := apart hn
  rw [sp,← ps]
  exact fun t v => u (plus (S i) t) ⟨i,tll (next _) (leP _ _),g.grow _ _ _ (leQ _ _) _ v⟩

theorem deadlines (h : Stages y P) :
    ∃ f, Computes (bit (jump y)) f ∧ ∀ s, MartinLof (jump y) s →
      ∃ l, ∀ i, l ≤ i → (∃ t, P i t s) → P i (f i) s := by
  obtain ⟨f,v,g⟩ := small_misses h
  refine ⟨f,v,fun s rnd => ?_⟩
  obtain ⟨l,r⟩ := summable (missed_stages h v) g rnd
  refine ⟨l,fun i hi => ?_⟩
  rintro ⟨t,p⟩
  exact not_not.mp fun hn => r i hi (plus t (f i)) ⟨leQ _ _,h.grow _ _ _ (leP _ _) _ p,hn⟩

end CohenInternal
