import MartinLR.TagCover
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

namespace Requests
open Blocks

/-- j is the zero-based level. Its positive paper index is S j. -/
def rebate (j : N M) := lo (div2 (S j))
def width (j w : N M) := S (S (cut (lo w) (rebate j)))
def tag (j w : N M) := cp (width j w) (cp j w)
def row (i : N M) := lo (hi i)
def word (i : N M) := hi (hi i)
def Valid (i : N M) :=
  i = tag (row i) (word i) ∧ S (row i) ≤ lo (word i) ∧ Level (lo (word i)) (word i)

@[simp] theorem row_tag (j w : N M) : row (tag j w) = j := by simp [row,tag]
@[simp] theorem word_tag (j w : N M) : word (tag j w) = w := by simp [word,tag]

theorem rebate_even (i : N M) : rebate (ev i) = i := by rw [rebate,div_odd,lo_cp]
theorem rebate_odd (i : N M) : rebate (S (ev i)) = S i := by rw [rebate,←evS,div_even,lo_cp]
theorem rebate_small (j : N M) : rebate j ≤ S j := by
  rcases parity j with ⟨i,rfl|rfl⟩
  · rw [rebate_even];exact ll (leP _ _) (.inr (next _))
  rw [rebate_odd];exact monoS (ll (leP _ _) (.inr (next _)))

theorem hi_bound (t : N M) : hi t ≤ t := by
  have e := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = t) (hi t)).mp rfl
  rcases e with ⟨⟨a,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpR a _) (.inl l)
  rw [p];exact zle _

theorem row_le (i : N M) : row i ≤ i := ll (lo_le _) (hi_bound i)
theorem length_le (i : N M) : lo (word i) ≤ i := ll (lo_le _) (ll (hi_bound _) (hi_bound i))

theorem validPC (a : Computes o f) : Check o (fun z => Valid (f z)) := by
  have p := a.right.left
  have q := a.right.right
  have r := ((compDiv _).ap p.succ).left
  exact (Check.eq a ((q.left.cut r).succ.succ.pair (p.pair q))).both
    ((Check.le p.succ q.left).both (levelPC q.left q))

theorem validP : LocalPred M (@Valid M) := (validPC (o:=bit (blank M)) ident).localPred

def First (U : Real M) (j n : N M) (x : Real M) :=
  stage U j n x ∧ ∀ t, t < n → ¬stage U j t x

def TrueTag (U : Real M) (i : N M) :=
  Valid i ∧ First U (row i) (lo (word i)) (sample (word i))

theorem truePC (h : TLe U A) (v : Normal U) : Check (bit A) (TrueTag U) := by
  exact (validPC ident).both ((v.check h ident.right.left ident.right.right.left
    ident.right.right).both (checkEvery (T:=fun i t =>
    ¬stage U (row i) t (sample (word i)))
      (v.check h ident.left.right.left ident.right ident.left.right.right).neg ident.right.right.left))

theorem listed (h : TLe U A) (v : Normal U) : Listed A (TrueTag U) :=
  ⟨fun i => TrueTag U (lo i),(truePC h v).pre ident.left,fun i =>
    ⟨fun p => ⟨0,by simpa only [lo_cp] using p⟩,fun ⟨_,a⟩ => by simpa only [lo_cp] using a⟩⟩

theorem First.move (h : First U j n x) (p : Agree x y n) : First U j n y :=
  ⟨stageL _ _ _ _ _ p h.1,fun t l r =>
    h.2 t l (stageL _ _ _ _ _ (fun i a => (p i (IU823FO.trans a l)).symm) r)⟩

theorem First.unique (h : First U j n x) (p : First U j m x) : n = m :=
  anti ((total _ _).resolve_right (fun l => h.2 m l p.1))
    ((total _ _).resolve_right (fun l => p.2 n l h.1))

theorem pow_strict (h : i < j) : pow i < pow j := by
  apply tll _ (pow_le (Sle.mpr h))
  rw [pow,pow,stretch_s]
  have e := strictR (pow i) (pow_pos i)
  rwa [p0] at e

theorem true_hits (h : Budget U) (p : OpenAt U j x) :
    ∃ w, TrueTag U (tag j w) ∧ InCyl x w := by
  obtain ⟨n,t⟩ := IU823FO.Machine.least (P:=fun n => stage U j n x)
    (stageD (RV.const _) (Num.const _) (Num.norm (IU823FO.V.root _)) (RV.const _))
    ((covered _ _ _).mp p)
  have b : S j ≤ n := (total _ _).resolve_right fun q =>
    ir _ (tll (pow_strict q) (ll (stretch_mono _ (size_pos (stageR _ _ _) t.1 _)) (h _ _)))
  refine ⟨Cyl x n,?_,own _ _⟩
  simp only [TrueTag,Valid,row_tag,word_tag,Cyl,lo_tab]
  exact ⟨⟨trivial,b,x,rfl⟩,First.move t (agreeCyl (sample_mem _))⟩

theorem true_at (p : TrueTag U i) (a : InCyl x (word i)) :
    First U (row i) (lo (word i)) x :=
  p.2.move ((sample_mem _).same a)

theorem disjoint (p : TrueTag U i) (q : TrueTag U k) (r : row i = row k)
    (a : InCyl x (word i)) (b : InCyl x (word k)) : i = k := by
  have h := true_at p a
  rw [r] at h
  have t := h.unique (true_at q b)
  have e : word i = word k := by
    have c := (level_iff _ _).mp p.1.2.2
    have d := (level_iff _ _).mp q.1.2.2
    refine c.trans ((cyl_eq ((sample_mem _).same a)).trans ?_)
    rw [t]
    exact (cyl_eq (b.same (sample_mem _))).trans d.symm
  exact p.1.1.trans ((show tag (row i) (word i) = tag (row k) (word k) by rw [r,e]).trans q.1.1.symm)

def Cylinder (i : N M) (x : Real M) := InCyl x (word i)
theorem cylR (i : N M) : Region M (Cylinder i) := fun a => inCylD a (Num.const _)
theorem cylL (l : lo (word i) ≤ n) : Local n (Cylinder i) :=
  fun _ _ a b => InCyl.transfer b (a.mono l)

theorem cylSize (i : N M) (l : lo (word i) ≤ n) :
    size (Cylinder i) n = pow (cut n (lo (word i))) := by
  have one : size (Cylinder i) (lo (word i)) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (sample (word i)) (lo (word i)))
    exact fun _ => ⟨fun ⟨_,h,t⟩ => h.trans (cyl_eq (InCyl.same t (sample_mem _))),
      fun e => ⟨_,e,sample_mem _⟩⟩
  obtain ⟨b,rfl⟩ := apart l
  rw [Exit.cut_plus,size_scale (cylR _) (cylL (refl _)),one];rfl

theorem width_exact (t : Valid i) : plus (lo i) (rebate (row i)) = S (S (lo (word i))) := by
  have p : lo i = S (S (cut (lo (word i)) (rebate (row i)))) := by
    exact (congrArg lo t.1).trans (lo_cp _ _)
  rw [p,sp,sp,comm,recover (ll (rebate_small _) t.2.1)]

theorem balance (p : Valid i) (l : i ≤ n) :
    stretch (size (Cylinder i) n) (rebate (row i)) =
      stretch (pow (cut n (lo i))) (S (S 0)) := by
  rw [cylSize i (ll (length_le _) l)]
  have z : stretch (stretch (stretch (pow (cut n (lo (word i)))) (rebate (row i))) (lo i))
        (lo (word i)) =
      stretch (stretch (stretch (pow (cut n (lo i))) (S (S 0))) (lo i)) (lo (word i)) := by
    rw [stretch_swap _ (S (S 0)) (lo i),scaled_cut (ll (lo_le i) l),
      ←stretch_assoc _ (rebate _) (lo i),comm (rebate _) (lo i),width_exact p,
      stretch_swap _ (S (S (lo (word i)))) (lo (word i)),scaled_cut (ll (length_le i) l),
      ←stretch_assoc,sp,sp,zp]
  exact anti (cancel_stretch (cancel_stretch (.inl z)))
    (cancel_stretch (cancel_stretch (.inl z.symm)))

end Requests
end MartinLR
