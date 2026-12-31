import LeastPredecessor.Internal.Price
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

abbrev Search (M : Model.{u}) := N M → N M → N M → Prop

def Decides (B : Real M) (P : Search M) :=
  Check (bit B) (fun i => P (lo i) (lo (hi i)) (hi (hi i)))

variable {P : Search M} {e : N M}

theorem Decides.use (p : Decides B P)
    (n : Computes (bit B) a) (j : Computes (bit B) b) (q : Computes (bit B) c) :
    Check (bit B) (fun i => P (a i) (b i) (c i)) := by
  simpa only [lo_cp,hi_cp] using Check.pre p (n.pair (j.pair q))

theorem Decides.commit (p : Decides B P)
    (n : Computes (bit B) a) (j : Computes (bit B) b) (q : Computes (bit B) c) :
    Check (bit B) (fun i => Machine.Smallest (P (a i) (b i)) (c i)) := by
  unfold Machine.Smallest
  apply Check.both (p.use n j q)
  apply checkEvery _ q
  exact (p.use (n.ap ident.left) (j.ap ident.left) ident.right).neg

theorem Decides.first (p : Decides B P) (h : ∃ q, P n j q) :
    ∃ q, Machine.Smallest (P n j) q :=
  Machine.least ((p.use (kon n) (kon j) ident).localPred (Num.norm (IU823FO.V.root M))) h

/-- The low component is the reverse deadline and word. The high component
    of a record can contain arbitrary finite search data. -/
def part (e : N M) (B : Real M) (P : Search M) (n j t : N M) (z : Real M) :=
  ∃ p, p < t ∧ Machine.Smallest (P n j) p ∧ paid e B (plus n (S j)) (lo p) z

def level (e : N M) (B : Real M) (P : Search M) (n t : N M) (z : Real M) :=
  ∃ j, j < t ∧ part e B P n j t z

def upper (e : N M) (B : Real M) (P : Search M) (n : N M) (z : Real M) :=
  ∃ t, level e B P n t z

def tails (e : N M) (B : Real M) (P : Search M) (l t : N M) (z : Real M) :=
  ∃ i, i < t ∧ level e B P (plus (S l) (S i)) t z

theorem partPC (e : N M) (p : Decides B P)
    (n : Computes (bit B) a) (j : Computes (bit B) b)
    (t : Computes (bit B) c) (s : Computes (bit B) f) :
    Check (bit B) (fun i => part e B P (a i) (b i) (c i) (sample (f i))) := by
  unfold part
  apply checkSome _ t
  exact (p.commit (n.ap ident.left) (j.ap ident.left) ident.right).both
    (paidPC e (Digits.fixed (TLe.refl B)) ((n.add j.succ).ap ident.left) ident.right.left
      (Digits.word (s.ap ident.left)))

theorem partL (e : N M) (B : Real M) (P : Search M) (n j t : N M) :
    Local t (part e B P n j t) := by
  rintro r s g ⟨p,h,f,u⟩
  have lt := llt (ll (lo_le (lo p)) (lo_le p)) h
  exact ⟨p,h,f,paidL _ _ _ _ _ _ (g.mono (.inr lt)) u⟩

theorem part_price (e : N M) (p : Decides B P) (n j t : N M) :
    stretch (size (part e B P n j t) t) (plus n (S j)) ≤ pow t := by
  by_cases hx : ∃ z, part e B P n j t z
  · obtain ⟨z,q,hq,hf,hp,_⟩ := hx
    have pr : Region M (part e B P n j t) := checked_region (partL e B P n j t) (partPC e p (kon n) (kon j) (kon t) ident)
    have le : lo (lo q) ≤ t := .inr (llt (ll (lo_le _) (lo_le _)) hq)
    apply ll _ (event_price hp le)
    apply stretch_mono
    apply size_mono pr (eventR _ _ _)
    rintro r ⟨u,_,hu,_,h⟩
    rwa [hf.eq hu]
  have eq : size (part e B P n j t) t = 0 :=
    (Card.zero (P:=slice (part e B P n j t) t) (fun _ ⟨z,_,v⟩ => hx ⟨z,v⟩)).value
  rw [eq,zero_stretch]
  exact zle _

theorem level_stages (e : N M) (p : Decides B P) : Stages B (level e B P) := by
  constructor
  · rintro n t x y g ⟨j,u,v⟩
    exact ⟨j,u,partL _ _ _ _ _ _ _ _ g v⟩
  · rintro n s t le x ⟨j,u,q,hq,h⟩
    exact ⟨j,tll u le,q,tll hq le,h⟩
  unfold level
  apply checkSome _ ident.right.left
  exact partPC e p ident.left.left ident.right ident.left.right.left ident.left.right.right

theorem level_price (e : N M) (p : Decides B P) (n t : N M) :
    stretch (size (level e B P n t) t) n ≤ pow t :=
  weighted_union (P:=fun j => part e B P n j t) (fun j => partL e B P n j t)
    (partPC e p (kon n) ident.left (kon t) ident.right) (fun j => part_price e p n j t) t

theorem tails_stages (e : N M) (p : Decides B P) : Stages B (tails e B P) := by
  have g := level_stages e p
  constructor
  · rintro l t x y h ⟨i,u,v⟩
    exact ⟨i,u,g.localAt _ _ _ _ h v⟩
  · rintro l s t h x ⟨i,u,v⟩
    exact ⟨i,tll u h,g.grow _ _ _ h _ v⟩
  unfold tails
  apply checkSome _ ident.right.left
  exact g.check (ident.left.left.succ.add ident.right.succ)
    ident.left.right.left ident.left.right.right

theorem tails_price (e : N M) (p : Decides B P) (l t : N M) :
    stretch (size (tails e B P l t) t) (S l) ≤ pow t :=
  weighted_union (P:=fun i => level e B P (plus (S l) (S i)) t)
    (fun _ => (level_stages e p).localAt _ _)
    ((level_stages e p).check ((kon (S l)).add ident.left.succ) (kon t) ident.right)
    (fun _ => level_price e p _ _) t

theorem upper_code (e : N M) (p : Decides B P) :
    ∃ W, TLe W B ∧ (∀ n z, OpenAt W n z ↔ upper e B P n z) ∧
      ∀ n t, stretch (size (stage W n t) t) n ≤ pow t := by
  obtain ⟨W,h,_,f⟩ := (level_stages e p).realize
  refine ⟨W,h,fun n z => ?_,fun n t => ?_⟩
  · rw [covered]
    exact exists_congr fun t => f n t z
  rw [show stage W n t = level e B P n t from funext fun z => propext (f _ _ z)]
  exact level_price _ p _ _

theorem test_code (e : N M) (p : Decides B P) :
    ∃ W, UniformOpen B W ∧ Budget W ∧
      ∀ l z, OpenAt W l z ↔ ∃ i, upper e B P (plus (S l) (S i)) z := by
  obtain ⟨W,h,_,f⟩ := (tails_stages e p).realize
  refine ⟨W,uniform_of_le h,?_,fun l z => ?_⟩
  · intro l t
    change stretch (size (stage W l t) t) (S l) ≤ pow t
    rw [show stage W l t = tails e B P l t from funext fun z => propext (f _ _ z)]
    exact tails_price _ p _ _
  rw [covered]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,_,v⟩ := (f _ _ _).mp ht
    exact ⟨i,t,v⟩
  rintro ⟨i,t,v⟩
  exact ⟨plus (S i) t,(f _ _ _).mpr ⟨i,tll (next _) (leP _ _),
    (level_stages e p).grow _ _ _ (leQ _ _) _ v⟩⟩

theorem avoid (e : N M) (p : Decides B P) (hr : MartinLof B r) :
    ∃ l, ∀ n, l ≤ n → ¬upper e B P n r := by
  obtain ⟨l,h⟩ := (tails_stages e p).pass (tails_price e p) hr
  refine ⟨S (S l),fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := apart hn
  rw [sp,← ps]
  rintro ⟨t,v⟩
  exact h (plus (S i) t) ⟨i,tll (next _) (leP _ _),
    (level_stages e p).grow _ _ _ (leQ _ _) _ v⟩

theorem charged (f : Machine.Smallest (P n j) q) (h : paid e B (plus n (S j)) (lo q) r) :
    upper e B P n r :=
  ⟨plus (S j) (S q),j,tll (next _) (leP _ _),q,tll (next _) (leQ _ _),f,h⟩

end LeastPredecessor.Internal
