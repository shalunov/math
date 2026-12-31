import MartinLR.Recurrence
import RR.ModelCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}

open IU8114.Exit RR.Internal.Consumer

def LeftIn (U : Real M) (n : N M) (r : Real M) := ¬stage U 0 n r

/-- Lower mass 2^(-d) on the complement of the zeroth level. -/
def Positive (U : Real M) (d : N M) :=
  ∀ n, pow n ≤ stretch (size (LeftIn U n) n) d

theorem leftR (U : Real M) (n : N M) : Region M (LeftIn U n) :=
  fun r => (stageR U 0 n r).neg

theorem leftL (U : Real M) (n : N M) : Local n (LeftIn U n) := (stageL _ _ _).neg

theorem pow_le (p : m ≤ n) : pow m ≤ pow n := by
  obtain ⟨d,rfl⟩ := apart p
  apply D.ind (r:=fun k => pow m ≤ pow (plus m k)) _ _ _ d
  · exact (Num.const _).le (stretchD (Num.const _) ((Num.const _).add (Num.norm (IU823FO.V.root M))))
  · rw [p0]; exact refl _
  intro i t
  rw [ps,pow,pow,stretch_s]
  exact ll t (leP _ _)

theorem Stages.region {P : N M → N M → Real M → Prop} (p : Stages B P) (j n : N M) :
    Region M (P j n) := by
  obtain ⟨U,_,_,e⟩ := p.realize
  rw [show P j n = stage U j n from funext fun x => propext (e _ _ _).symm]
  exact stageR _ _ _

def Cheap (U : Real M) (j n : N M) :=
  stretch (size (LeftIn U n) n) (S j) ≤ pow n

theorem cheapPC (u : TLe U B) (v : Normal U) (p : Computes (bit B) a)
    (q : Computes (bit B) b) : Check (bit B) (fun i => Cheap U (a i) (b i)) := by
  have t : Computes (bit B) (fun i => size (LeftIn U (b i)) (b i)) := by
    apply countLevelPC (T:=fun i => slice (LeftIn U (b i)) (b i)) _ q
      (fun _ _ ⟨r,h,_⟩ => ⟨r,h⟩)
    have z := q.ap ident.left
    exact ((levelPC z ident.right).both (v.check u (kon 0) z ident.right).neg).congr
      fun _ => (slice_iff (leftL _ _) _).symm
  exact Check.le (shiftPC t p.succ) (shiftPC (kon 1) q)

def Filtered (U : Real M) (w j n : N M) (r : Real M) :=
  ∃ t, t < n ∧ plus (lo w) t ≤ n ∧ Cheap U j t ∧
    InCyl r w ∧ LeftIn U t (tail r (lo w))

theorem filteredStages (u : TLe U B) (v : Normal U) (w : N M) :
    Stages B (Filtered U w) := by
  constructor
  · rintro j n r s a ⟨t,h,b,c,p,z⟩
    exact ⟨t,h,b,c,p.transfer (a.mono (ll (leP _ _) b)),leftL _ _ _ _ (tail_agree (a.mono b)) z⟩
  · rintro j s n l r ⟨t,h,b,g⟩
    exact ⟨t,tll h l,ll b l,g⟩
  unfold Filtered
  apply checkSome _ ident.right.left
  refine (Check.le ((kon _).add ident.right) ident.left.right.left).both
    ((cheapPC u v ident.left.left ident.right).both
      ((inCylPC ident.left.right.right (kon w)).both ?_))
  have c := Computes.tab (r:=fun i => bit (tail (sample (hi (hi (lo i)))) (lo w)))
    (ident.right (o:=bit B))
    ((samplePC ident.left.left.right.right ((kon (lo w)).add ident.right)).cong
      (fun _ => (tail_bit _ _ _).symm))
  exact (Check.eq (Computes.ap u ((kon 0).pair c)) (kon 1)).neg.congr fun _ =>
    not_congr (bit_one.trans (v _ _ _).symm)

theorem filteredPaid (u : TLe U B) (v : Normal U) (w j n : N M) :
    stretch (size (Filtered U w j n) n) (S j) ≤ pow n := by
  have h := filteredStages u v w
  by_cases e : ∃ x, Filtered U w j n x
  · obtain ⟨x,s,b,c,p,_⟩ := e
    have z := min_spec (P:=Cheap U j) (cheapPC u v (kon j) ident).localPred ⟨s,p⟩
    let t := minim (Cheap U j)
    have q (k) (a : Cheap U j k) : t ≤ k := (total _ _).resolve_right fun l => z.2 _ l a
    have l := ll (sum_mono (refl (lo w)) (q s p)) c
    let P := fun y => InCyl y w ∧ LeftIn U t (tail y (lo w))
    have d : Region M P := fun y => (inCylD y (Num.const _)).and (leftR _ _ (tailD y (Num.const _)))
    have f : Local (plus (lo w) t) P :=
      fun _ _ a r => ⟨r.1.transfer (a.mono (leP _ _)),leftL _ _ _ _ (tail_agree a) r.2⟩
    have g := size_mono (Stages.region h j n) d n (by
      rintro r ⟨k,_,_,a,i,v⟩
      exact ⟨i,fun z => v (stage_mono (q _ a) _ z)⟩)
    have i : Inside (suffix (lo w) t) := graph_exists
      (cylD (tailD (sampleD (Num.norm (IU823FO.V.root M))) (Num.const _)) (Num.const _))
    have m : size P (plus (lo w) t) ≤ size (LeftIn U t) t := by
      apply (size_card d _).le (size_card (leftR _ _) _) i
      · rintro _ ⟨y,rfl,_,r⟩
        exact ⟨_,suffix_word _ _ _,r⟩
      rintro _ _ ⟨y,rfl,a,_⟩ ⟨r,rfl,b,_⟩ u
      rw [suffix_word,suffix_word] at u
      exact cyl_eq (reassemble ((sample_mem _).same a) ((sample_mem _).same b)
        (agreeCyl (by rw [u];exact own _ _)))
    have hpay : stretch (size P (plus (lo w) t)) (S j) ≤ pow (plus (lo w) t) :=
      ll (stretch_mono _ m) (ll z.1 (pow_le (leQ _ _)))
    obtain ⟨k,rfl⟩ := apart l
    rw [size_scale d f] at g
    exact ll (stretch_mono _ g) (scale_le hpay _)
  have z := (Card.zero (P:=slice (Filtered U w j n) n) (fun _ ⟨r,_,t⟩ => e ⟨r,t⟩)).value
  rw [size,z,zero_stretch]
  exact zle _

theorem positive_tail (u : TLe U B) (v : Normal U) (h : MartinLof B r)
    (t : ¬OpenAt U 0 (tail r i)) : ∃ d, Positive U d := by
  let w := Cyl r i
  obtain ⟨j,e⟩ := (filteredStages u v w).pass (filteredPaid u v w) h
  refine ⟨S j,fun n => (total _ _).resolve_right fun z => ?_⟩
  apply e (S (plus i n))
  refine ⟨n,ltS.mpr (leQ _ _),?_,.inr z,own _ _,?_⟩
  · rw [show lo w = i from lo_tab _ _]
    exact .inr (next _)
  rw [show lo w = i from lo_tab _ _]
  exact fun s => t (stage_open _ s)

def Project (K : Real M) (i p w n : N M) (x : Real M) :=
  stage K 0 n (paste (sample p) x i) ∨
    lo w ≤ n ∧ ¬InCyl (paste (sample p) x i) w

theorem paste_local (p : Real M) (i : N M) (v : Agree x y n) :
    Agree (paste p x i) (paste p y i) n := by
  intro j t
  rw [paste_bit,paste_bit]
  split
  · rfl
  rename_i l
  obtain ⟨a,rfl⟩ := apart ((total _ _).resolve_right l)
  rw [Exit.cut_plus]
  exact v _ (llt (leQ _ _) t)

theorem pasted (p i : N M) (a : Computes o f) (d : Computes o b) :
    Computes o (fun z => bit (paste (sample p) (sample (f z)) i) (b z)) :=
  (d.iflt (kon i) (samplePC (kon p) d) (samplePC a (d.cut (kon i)))).cong
    (fun _ => (paste_bit _ _ _ _).symm)

theorem projectStages (h : TLe K B) (z : Normal K) (i p w : N M) :
    Stages B (fun _ => Project K i p w) := by
  constructor
  · intro j n x y a
    have d := paste_local (sample p) i a
    exact Or.imp (stageL _ _ _ _ _ d) fun ⟨t,b⟩ =>
      ⟨t,fun s => b (s.transfer (fun k l => (d k (tll l t)).symm))⟩
  · exact fun _ _ _ l r => Or.imp (stage_mono l _) (fun ⟨t,b⟩ => ⟨ll t l,b⟩)
  have c := Computes.tab (r:=fun z => bit (paste (sample p) (sample (hi (hi z))) i))
    (ident.right.left (o:=bit B)) (pasted p i ident.left.right.right ident.right)
  have s := (Check.eq (Computes.ap h ((kon 0).pair c)) (kon 1)).congr fun _ =>
    bit_one.trans (z _ _ _).symm
  have b : Check (bit B) (fun t => InCyl (paste (sample p) (sample (hi (hi t))) i) w) :=
    checkEvery (T:=fun t j => bit (paste (sample p) (sample (hi (hi t))) i) j =
      bool (look w j)) (Check.eq (pasted p i ident.left.right.right ident.right)
        (((kon w).look ident.right).bool)) (kon _)
  exact (s.neg.both ((Check.le (kon (lo w)) ident.right.left).both b.neg).neg).neg.congr
    fun _ => by unfold Project; rw [← not_or,not_not]

theorem paste_tail (r : Real M) (i : N M) :
    paste (sample (Cyl r i)) (tail r i) i = r := by
  apply Real.by_bit
  intro j
  rw [paste_bit]
  split
  · rename_i t
    exact (agreeCyl (sample_mem _) _ t).symm
  rename_i t
  obtain ⟨a,rfl⟩ := apart ((total _ _).resolve_right t)
  rw [Exit.cut_plus,tail_bit]

theorem tail_paste (r x : Real M) (i : N M) : tail (paste r x i) i = x := by
  apply Real.by_bit
  intro j
  rw [tail_bit,paste_bit,ite_eq_right (nlt (leP _ _)),Exit.cut_plus]

/-- Positive subclass in the internal effective closed-set presentation. -/
theorem subclass (lr : ∀ z, MartinLof B z → MartinLof A z) (a : TLe U A) (l : k < pow d) (p : Cap U d k) :
    ∃ Q e, TLe Q B ∧ Normal Q ∧ Positive Q e ∧
      ∀ x, ¬OpenAt Q 0 x → ¬OpenAt U 0 x := by
  obtain ⟨D,b,_,_,_,_,_,_,_,_,_,z,h⟩ := relative_universal_recurrence B
  obtain ⟨K,g,t,v⟩ := (uniform_of_le b).normalize
  have random (x) (r : ¬OpenAt K 0 x) := (h x (fun u => r ((v _ _).mpr u))).1
  have nonempty : ∃ r, ¬OpenAt K 0 r := by
    obtain ⟨r,e⟩ := z
    exact ⟨r,fun u => e ((v _ _).mp u)⟩
  obtain ⟨V,f,n,w⟩ := (uniform_of_le a).normalize
  have cover (r) (q : ¬ OpenAt K 0 r) : ∃ i, ¬ OpenAt U 0 (tail r i) := by
    obtain ⟨i,s⟩ := positive_closed_recurrence f l
      (cap_mono (fun x => (w 0 x).mp) p) (lr _ (random r q))
    refine ⟨i,fun u => ?_⟩
    obtain ⟨m,y⟩ := (covered _ _ _).mp ((w _ _).mpr u)
    exact s m ((n _ _ _).mp y)
  obtain ⟨i,c,⟨r,q,j⟩,e⟩ := Branch.cylinder nonempty cover
  obtain ⟨Q,u,o,s⟩ := (projectStages g t i (Cyl r i) c).realize
  have eq (x) : ¬OpenAt Q 0 x ↔
      ¬OpenAt K 0 (paste (sample (Cyl r i)) x i) ∧ InCyl (paste (sample (Cyl r i)) x i) c := by
    constructor
    · intro no
      constructor
      · intro y
        obtain ⟨m,h⟩ := (covered _ _ _).mp y
        exact no (stage_open _ ((s _ _ _).mpr (.inl h)))
      exact not_not.mp fun d => no (stage_open _ ((s _ (lo c) _).mpr (.inr ⟨refl _,d⟩)))
    rintro ⟨l,b⟩ h
    obtain ⟨m,a⟩ := (covered _ _ _).mp h
    exact ((s _ _ _).mp a).elim (fun t => l (stage_open _ t)) (fun t => t.2 b)
  obtain ⟨e',g'⟩ := positive_tail u o (random r q) ((eq (tail r i)).mpr (by
    rw [paste_tail]; exact ⟨q,j⟩))
  refine ⟨Q,e',u,o,g',fun x y => ?_⟩
  obtain ⟨a,b⟩ := (eq _).mp y
  have c := e _ a b
  rwa [tail_paste] at c

end MartinLR
