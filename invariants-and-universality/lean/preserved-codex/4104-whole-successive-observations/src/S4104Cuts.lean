import S4104Objects
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

variable {J i t d b : V}
def PrefixCuts (θ a j J : V) :=
  graph J (fun i => le i θ) (fun v => le v a) ∧
  ∀ i u, val J i u ↔ le i θ ∧ sup j i u

theorem prefixCutsExist (H : ZF V) (ha : ord a)
    (g : graph j (el θ) (fun v => le v a)) :
    ∃ J, PrefixCuts θ a j J := by
  refine makeGraph H (allIndices H θ) (sup j)
    (ex (both (pairF 1 2 0) (supF 3 2 0))) (fun _ => j)
    (by intros; simp only [exS,andS,pairS,supS,push])
    (fun _ _ _ u => leOfSub H (ordSup ha g u) ha (subSup ha g u)) ?_
  intro i _
  obtain ⟨u,h,_⟩ := supExists H ha g i
  exact ⟨u,fun v => ⟨fun l => ext H fun x => (l x).trans (h x).symm,fun k => k.symm ▸ h⟩⟩

theorem succOrd {i t : V} (oi : ord i) (it : succ i t) : ord t := by
  constructor
  · intro x hx y hy
    apply (it y).mpr
    rcases (it x).mp hx with xi|rfl
    · exact .inl (oi.1 x xi y hy)
    exact .inl hy
  · intro x hx
    rcases (it x).mp hx with xi|rfl
    · exact oi.2 _ xi
    exact oi.1

theorem upTo {i t : V} (H : ZF V) (ot : ord t) (it : i ∈ t)
    {d : V} (s : succ i d) : le d t := by
  apply leOfSub H (succOrd (ordMember ot it) s) ot
  intro r h
  rcases (s _).mp h with k|rfl
  · exact ot.1 _ it _ k
  exact it

theorem cutZero (g : PrefixCuts θ a j J) (v : void i) (e : val J i b) : void b := by
  intro x hx
  obtain ⟨k,_,ki,_⟩ := (((g.2 _ _).mp e).2 _).mp hx
  exact v _ ki

theorem cutSuccessor {u v : V} (g : PrefixCuts θ a j J)
    (gj : graph j (el θ) (fun v => le v a)) (s : succ i t)
    (l : val J i u) (e : val j i v) (r : val J t b) :
    ∀ x, x ∈ b ↔ x ∈ u ∨ x ∈ v := by
  have p := ((g.2 _ _).mp l).2
  have q := ((g.2 _ _).mp r).2
  intro x
  rw [q,p]
  constructor
  · rintro ⟨k,w,kt,kw,xw⟩
    rcases (s _).mp kt with h|rfl
    · exact .inl ⟨_,_,h,kw,xw⟩
    exact .inr ((unique gj kw e) ▸ xw)
  · rintro (⟨k,w,ki,kw,xw⟩|xv)
    · exact ⟨_,_,(s _).mpr (.inl ki),kw,xw⟩
    exact ⟨_,_,(s _).mpr (.inr rfl),e,xv⟩

/-- At a limit the prefix cut is the supremum of the previous
prefix cuts themselves, regardless of cofinality. -/
theorem cutLimit (H : ZF V) (ot : ord θ) (g : PrefixCuts θ a j J)
    (l : lim t) (v : val J t b) : sup J t b := by
  obtain ⟨ht,p⟩ := (g.2 _ _).mp v
  have h := leOrd ot ht
  intro x
  rw [p]
  constructor
  · rintro ⟨k,u,kt,ku,xu⟩
    obtain ⟨d,s⟩ := adjunction H k k
    have dt : d ∈ t := (upTo H h kt s).resolve_right (fun r => l.2 ⟨k,r ▸ s⟩)
    obtain ⟨y,dy⟩ := total g.1 (show le d θ from .inl (subOfLe ot ht d dt))
    exact ⟨d,y,dt,dy,(((g.2 _ _).mp dy).2 x).mpr ⟨k,u,(s _).mpr (.inr rfl),ku,xu⟩⟩
  · rintro ⟨k,u,kt,ku,xu⟩
    obtain ⟨r,d,rk,rd,xd⟩ := (((g.2 _ _).mp ku).2 x).mp xu
    exact ⟨r,d,h.1 k kt r rk,rd,xd⟩

/-- Separation of the bad indices followed by internal Foundation is
essential. The ambient membership relation need not be well-founded. -/
theorem allZero (H : ZF V) (ot : ord θ) (g : PrefixCuts θ a j J)
    (gj : graph j (el θ) (fun v => le v a))
    (step : ∀ i, i ∈ θ → ∀ u v, val J i u → void u → val j i v → void v) :
    ∀ i b, val J i b → void b := by
  obtain ⟨T,hT⟩ := allIndices H θ
  obtain ⟨A,hA⟩ := sep H T (fun k => ∃ u, val J k u ∧ ¬void u)
    (ex (both (valF 2 1 0) (.imp (zeroF 0) .bot)))
    (fun _ => J) (by intro; simp only [exS,andS,valS,zeroS,sat,push,Not])
  intro i b v
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,hk,minimal⟩ := H.2.1 A (fun q => q i ((hA i).mpr
    ⟨(hT i).mpr (typed g.1 v).1,b,v,ne⟩))
  obtain ⟨_,u,ku,bad⟩ := (hA k).mp hk
  have kθ := (typed g.1 ku).1
  have prev (r y : V) (rk : r ∈ k) (ry : val J r y) : void y :=
    Classical.byContradiction fun p => minimal r rk ((hA r).mpr
      ⟨(hT r).mpr (typed g.1 ry).1,y,ry,p⟩)
  apply bad
  by_cases zero : void k
  · exact cutZero g zero ku
  by_cases sk : ∃ r, succ r k
  · obtain ⟨r,s⟩ := sk
    have rk := (s _).mpr (.inr rfl)
    have rθ := subOfLe ot kθ r rk
    obtain ⟨y,ry⟩ := total g.1 (show le r θ from .inl rθ)
    obtain ⟨d,rd⟩ := total gj rθ
    have zy := prev _ _ rk ry
    have zd := step r rθ y d ry zy rd
    exact fun x hx => ((cutSuccessor g gj s ry rd ku x).mp hx).elim (zy x) (zd x)
  intro x hx
  obtain ⟨r,y,rk,ry,xy⟩ := (cutLimit H ot g ⟨zero,sk⟩ ku x).mp hx
  exact prev r y rk ry x xy
end IU4104.Successive
