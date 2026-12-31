import CohenInternal.Closed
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
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def rankCost (n : N M) := plus (lo n) (S (hi n))

def reserve (m : N M) := plus (S (rankCost (lo m))) (S (hi m))

def sectionAt (P : N M → N M → Real M → Prop) (n i : N M) := P (cp n i)

theorem section_stages (u : Stages y P) (n : N M) : Stages y (sectionAt P n) :=
  ⟨fun _ _ => u.localAt _ _,fun _ _ _ => u.grow _ _ _,
    u.check ((kon n).pair ident.left) ident.right.left ident.right.right⟩

theorem reserve_cutoffs (u : Stages y P) :
    ∃ f, Computes (bit (jump y)) f ∧
      ∀ m t, stretch (size (missed P f m t) t) (reserve m) ≤ pow t := by
  have pc : Computes (bit y) (reserve (M:=M)) :=
    (ident.left.left.add ident.left.right.succ).succ.add ident.right.succ
  obtain ⟨f,h,g⟩ := near_cutoffs u pc
  refine ⟨f,h,fun i t => ?_⟩
  by_cases l : f i ≤ t
  · unfold missed
    simpa only [l,true_and] using g i t l
  have eq : size (missed P f i t) t = 0 :=
    (Card.zero (P:=slice (missed P f i t) t) (fun _ ⟨_,_,r⟩ => l r.1)).value
  rw [eq,zero_stretch]
  exact zle _

def enlarge (P : N M → N M → Real M → Prop) (f : Fn M) (n t : N M) (z : Real M) :=
  ∃ i, i < t ∧ f (cp n i) ≤ t ∧ ¬ P (cp n i) (f (cp n i)) z

theorem enlarge_stages (u : Stages y P) (v : Computes (bit (jump y)) f) :
    Stages (jump y) (enlarge P f) := by
  constructor
  · rintro n t x y a ⟨i,h,b,c⟩
    exact ⟨i,h,b,fun p => c (u.localAt _ _ _ _ (flip (a.mono b)) p)⟩
  · rintro n t h g x ⟨i,a,b,c⟩
    exact ⟨i,tll a g,ll b g,c⟩
  have q : Stages (jump y) P := ⟨u.localAt,u.grow,Computes.trans (le_jump y) u.program⟩
  unfold enlarge
  apply checkSome _ ident.right.left
  have c := v.ap (ident.left.left.pair ident.right)
  exact (Check.le c ident.left.right.left).both
    (q.check (ident.left.left.pair ident.right) c ident.left.right.right).neg

theorem enlarge_hit (f : Fn M) (u : closedRow (sectionAt P n) i x) :
    ∃ t, enlarge P f n t x :=
  ⟨plus (S i) (f (cp n i)),i,tll (next _) (leP _ _),leQ _ _,u _⟩

theorem pair_cost {U R T : Real M → Prop} (d : Region M U) (r : Region M R)
    (q : Region M T) (a : stretch (size R t) (S n) ≤ pow t)
    (b : stretch (size T t) (S n) ≤ pow t) (s : ∀ x, U x → R x ∨ T x) :
    stretch (size U t) n ≤ pow t := by
  apply ll _ (plus_bound a b)
  apply stretch_mono
  apply union_count (size_card d _) (size_card r _) (size_card q _) (slice_local r _) (slice_local q _)
  rintro w ⟨x,e,g⟩
  exact (s _ g).imp (fun v => ⟨x,e,v⟩) (fun v => ⟨x,e,v⟩)

theorem charge_down {U : Real M → Prop} (d : Region M U) (l : Local h U) (a : h ≤ t)
    (b : stretch (size U t) n ≤ pow t) : stretch (size U h) n ≤ pow h := by
  obtain ⟨w,rfl⟩ := apart a
  rw [size_scale d l,stretch_swap,pow,stretch_assoc] at b
  exact cancel_stretch b

def errors (P : N M → N M → Real M → Prop) (f : Fn M) (n h t : N M) (x : Real M) :=
  ∃ i, i < h ∧ missed P f (cp n i) t x

theorem errorsR (u : Stages y P) (v : Computes (bit (jump y)) f) (n h t : N M) :
    Region M (errors P f n h t) := by
  intro Γ C X x
  apply D.exN
  let i := Num.norm (IU823FO.V.last C)
  exact (i.lt (Num.const _)).and
    (stageVarD (missed_stages u v) ((Num.const n).cp i) (Num.const _) x.up)

theorem errors_price (u : Stages y P) (v : Computes (bit (jump y)) f)
    (a : ∀ m t, stretch (size (missed P f m t) t) (reserve m) ≤ pow t) (n h t : N M) :
    stretch (size (errors P f n h t) t) (S (rankCost n)) ≤ pow t := by
  have g := missed_stages u v
  apply weighted_union (P:=fun i => missed P f (cp n i) t) (fun _ => g.localAt _ _)
    (g.check ((kon n).pair ident.left) (kon t) ident.right) _ h
  intro i
  simpa only [reserve,lo_cp,hi_cp] using a (cp n i) t

variable {F : N M → Real M → N M → Prop}
theorem enlarge_price (u : Stages y P) (v : Computes (bit (jump y)) f)
    (a : ∀ m t, stretch (size (missed P f m t) t) (reserve m) ≤ pow t)
    (g : single (F n)) (q : ∀ i z, closedRow (sectionAt P n) i z →
      component e d V (F n) (S (rankCost n)) i z) (h : N M) :
    stretch (size (enlarge P f n h) h) (rankCost n) ≤ pow h := by
  have b := section_stages u n
  obtain ⟨t,r⟩ := closed_price b g q h
  have w := enlarge_stages u v
  have l := w.localAt n h
  have c : Region M (enlarge P f n h) := by
    intro Γ C X x
    exact stageVarD w (Num.const _) (Num.const _) x
  apply charge_down c l (leP h t)
  have r' : stretch (size (remaining (sectionAt P n) h (plus h t)) (plus h t))
      (S (rankCost n)) ≤ pow (plus h t) := by
    have m := size_mono (remainingR b h (plus h t)) (remainingR b h t) (plus h t)
      (fun _ ⟨i,p,x⟩ => ⟨i,p,fun z => x (b.grow _ _ _ (leQ h t) _ z)⟩)
    rw [comm h t,size_scale (remainingR b _ _) (remainingL b _ _)] at m
    rw [comm h t]
    apply ll (stretch_mono _ m)
    rw [stretch_swap,pow,stretch_assoc]
    exact stretch_mono _ r
  apply pair_cost c (remainingR b _ _) (errorsR u v _ _ _) r' (errors_price u v a n h _)
  rintro x ⟨i,m,z,w⟩
  by_cases p : P (cp n i) (plus h t) x
  · exact .inr ⟨i,m,ll z (leP _ _),p,w⟩
  exact .inl ⟨i,m,p⟩

end CohenInternal
