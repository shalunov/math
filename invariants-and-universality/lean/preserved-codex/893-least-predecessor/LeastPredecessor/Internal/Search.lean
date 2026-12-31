import LeastPredecessor.Internal.Certificate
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

variable {e g p : N M}

def nine (x : N M) := plus (ev (ev (ev x))) x
def ten (x : N M) := plus (nine x) x

theorem ninePC (u : Computes o a) : Computes o (fun i => nine (a i)) := by
  have p := u.add u
  have q := p.add p
  exact (q.add q).add u

theorem nine_scale (n t : N M) : nine (stretch n t) = stretch (nine n) t := by
  simp only [nine,ev,stretch_add]

theorem ten_scale (n t : N M) : ten (stretch n t) = stretch (ten n) t := by
  simp only [ten,nine_scale,stretch_add]

theorem ten_mono (h : n ≤ m) : ten n ≤ ten m := by
  have p := sum_mono h h
  have q := sum_mono p p
  exact sum_mono (sum_mono (sum_mono q q) h) h

/-- At depth t + |w|, the sample cylinder w has exactly 2^t descendants. -/
def enough (e d g : N M) (A G : Real M) (w k q t : N M) :=
  nine (pow t) < ten (size (pieces e d g A G w k q t) (plus t (lo w)))

theorem enough_grow (u : enough e d g A G w k q t) (l : t ≤ n) :
    enough e d g A G w k q n := by
  obtain ⟨b,rfl⟩ := apart l
  have le := size_mono (piecesR e d g A G w k q t)
    (piecesR e d g A G w k q (plus t b)) (plus (plus t (lo w)) b)
    (fun _ z => pieces_grow l z)
  rw [size_scale (piecesR _ _ _ _ _ _ _ _ _) (piecesL _ _ _ _ _ _ _ _ _)] at le
  have a := stretch_lt b u
  rw [← nine_scale,← ten_scale] at a
  unfold enough
  rw [show pow (plus t b) = stretch (pow t) b from stretch_assoc _ _ _,
      add_assoc t b (lo w),comm b (lo w),← add_assoc]
  exact tll a (ten_mono le)

theorem enoughPC (e d g : N M) (p : TLe A B) {X : N M → Real M} (u : Digits B X)
    (w : N M) (k : Computes (bit B) a) (q : Computes (bit B) b) (t : Computes (bit B) c) :
    Check (bit B) (fun i => enough e d g A (X i) w (a i) (b i) (c i)) := by
  have hc := sizePC (P:=fun i => pieces e d g A (X i) w (a i) (b i) (c i))
    (t.add (kon (lo w))) (fun _ => piecesL _ _ _ _ _ _ _ _ _)
    (piecesPC e d g p (u.pre ident.left) w (k.ap ident.left) (q.ap ident.left)
      (t.ap ident.left) ident.right)
  exact Check.lt (ninePC (shiftPC (kon 1) t)) ((ninePC hc).add hc)

/-- The address j is the canonical internal word itself. Noncanonical indices
    are left empty. Record p contains ((deadline, reverse word), generic word). -/
def valid (e d g : N M) (A : Real M) (w : N M) : Search M :=
  fun n j p => Level (lo j) j ∧ lo j ≤ lo (hi p) ∧ lo (hi (lo p)) ≤ lo (hi p) ∧
    InCyl (sample (hi p)) j ∧ InCyl (sample (hi p)) (hi (lo p)) ∧
    enough e d g A (sample (hi p)) w (plus n (S j)) (lo p) (lo (hi p))

theorem valid_decides (e d g w : N M) (u : TLe A B) : Decides B (valid e d g A w) := by
  unfold Decides valid
  have j := ident.right.left (o:=bit B)
  have q := ident.right.right.left (o:=bit B)
  have z := ident.right.right.right (o:=bit B)
  exact (levelPC j.left j).both ((Check.le j.left z.left).both
    ((Check.le q.right.left z.left).both ((inCylPC z j).both ((inCylPC z q.right).both
      (enoughPC e d g u (Digits.word z) w (ident.left.add j.succ) q z.left)))))

theorem success (hj : Level (lo j) j) (hu : InCyl G j) (hk : InCyl G (hi q))
    (he : enough e d g A G w (plus n (S j)) q t) :
    ∃ p, Machine.Smallest (valid e d g A w n j) p := by
  let z := plus t (plus (lo j) (lo (hi q)))
  have h₁ : lo j ≤ z := ll (leP _ _) (leQ _ _)
  have h₂ : lo (hi q) ≤ z := ll (leQ _ _) (leQ _ _)
  have a := sample_agrees G z
  apply (valid_decides e d g w (TLe.refl A)).first
  refine ⟨cp q (Cyl G z),?_⟩
  simp only [valid,lo_cp,hi_cp,Cyl,lo_tab]
  refine ⟨hj,h₁,h₂,hu.transfer (a.mono h₁),hk.transfer (a.mono h₂),?_⟩
  change enough e d g A (sample (Cyl G z)) w (plus n (S j)) q z
  unfold enough
  rw [← pieces_change a]
  exact enough_grow he (leP _ _)

theorem extends_word (hp : Machine.Smallest (valid e d g A w n j) p)
    (u : InCyl G (hi p)) : InCyl G j ∧ InCyl G (hi (lo p)) := by
  obtain ⟨_,a,b,c,f,_⟩ := hp.1
  have h := (sample_mem _).same u
  exact ⟨c.transfer (h.mono a),f.transfer (h.mono b)⟩

def committed (e d g : N M) (A : Real M) (w n t : N M) (G : Real M) :=
  ∃ j, j < t ∧ ∃ p, p < t ∧ lo (hi p) ≤ t ∧
    Machine.Smallest (valid e d g A w n j) p ∧ InCyl G (hi p)

def cover (e d g : N M) (A : Real M) (w n : N M) (G : Real M) :=
  ∃ j p, Machine.Smallest (valid e d g A w n j) p ∧ InCyl G (hi p)

theorem cover_stages (e d g : N M) (A : Real M) (w : N M) :
    Stages A (committed e d g A w) := by
  constructor
  · rintro n t x y v ⟨j,a,p,b,f,l,u⟩
    exact ⟨j,a,p,b,f,l,u.transfer (v.mono f)⟩
  · rintro n s t v x ⟨j,a,p,b,f,l,u⟩
    exact ⟨j,tll a v,p,tll b v,ll f v,l,u⟩
  unfold committed
  apply checkSome _ ident.right.left
  apply checkSome _ ident.left.right.left
  exact (Check.le ident.right.right.left ident.left.left.right.left).both
    (((valid_decides e d g w (TLe.refl A)).commit ident.left.left.left ident.left.right ident.right).both
      (inCylPC ident.left.left.right.right ident.right.right))

theorem cover_code (e d g : N M) (A : Real M) (w : N M) :
    ∃ U, TLe U A ∧ ∀ n G, OpenAt U n G ↔ cover e d g A w n G := by
  obtain ⟨U,h,_,v⟩ := (cover_stages e d g A w).realize
  refine ⟨U,h,fun n G => ?_⟩
  rw [covered]
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨j,_,q,_,_,a,b⟩ := (v _ _ _).mp p
    exact ⟨j,q,a,b⟩
  rintro ⟨j,p,u,hp⟩
  exact ⟨plus (plus (S j) (S p)) (lo (hi p)),(v _ _ _).mpr
    ⟨j,tll (next _) (ll (leP _ _) (leP _ _)),p,tll (next _) (ll (leQ _ _) (leP _ _)),
      leQ _ _,u,hp⟩⟩

def upperAt (e d g : N M) (A V : Real M) (w : N M) :=
  upper e (join A V) (valid e d g A w)

theorem upper_effective (e d g : N M) (A V : Real M) (w : N M) :
    ∃ W, TLe W (join A V) ∧ (∀ n z, OpenAt W n z ↔ upperAt e d g A V w n z) ∧
      ∀ n t, stretch (size (stage W n t) t) n ≤ pow t :=
  upper_code e (valid_decides e d g w (join_l A V))

theorem upper_tail_test (e d g : N M) (A V : Real M) (w : N M) :
    ∃ W, UniformOpen (join A V) W ∧ Budget W ∧
      ∀ l z, OpenAt W l z ↔ ∃ i, upperAt e d g A V w (plus (S l) (S i)) z :=
  test_code e (valid_decides e d g w (join_l A V))

theorem upper_avoid (e d g w : N M) (u : MartinLof (join A V) s) :
    ∃ l, ∀ n, l ≤ n → ¬upperAt e d g A V w n s :=
  avoid e (valid_decides e d g w (join_l A V)) u

theorem cover_carries (u : cover e d g A w n G) :
    ∃ (t : N M) (D : Real M → Prop), Region M D ∧ Local (plus t (lo w)) D ∧
      nine (pow t) < ten (size D (plus t (lo w))) ∧
      (∀ r, D r → InCyl r w) ∧ ∀ r, D r → ∀ V s,
        Runs d (input A G r) V → Runs g (input A G r) s → upperAt e d g A V w n s := by
  obtain ⟨j,p,hp,hg⟩ := u
  have h := hp.1.2.2.2.2.2
  refine ⟨lo (hi p),pieces e d g A (sample (hi p)) w (plus n (S j)) (lo p) (lo (hi p)),
    piecesR _ _ _ _ _ _ _ _ _,piecesL _ _ _ _ _ _ _ _ _,h,fun _ a => a.1,?_⟩
  intro r hr V s hV hs
  exact charged hp ((hr.2.rectangle ((sample_mem _).same hg) (same _ _)).sound hV hs)

end LeastPredecessor.Internal
