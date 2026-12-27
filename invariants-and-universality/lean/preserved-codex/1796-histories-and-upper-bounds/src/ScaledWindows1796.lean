import FractionScaling1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R x f V : M.obj} {a b c t : Radius M}

theorem factor_between (h : Strict a b) :
    ∃ t c, Strict (unitRadius M) t ∧ Times t a c ∧ Strict c b := by
  obtain ⟨z,l,r⟩ := h.between
  obtain ⟨t,s⟩ := times_exists (reciprocal a) z
  obtain ⟨c,u⟩ := times_exists a t
  have e := Times.cancel_both s u
  have no : ¬t.le (unitRadius M) :=
    fun k => l.2 (le_radius e.1 (u.swap.monotone (Times.one _) k (radius_self _)))
  exact ⟨t,c,⟨(radius_le_total _ _).resolve_right no,no⟩,u.swap,r.left e.2⟩

theorem scaled_window (q : Fractions M Q) (u : UpperCut M Q x) (pos : x ≠ Q)
    (h : Strict (unitRadius M) t) :
    ∃ a b c, Strict a b ∧ ¬M.mem (frac b) x ∧ Times t a c ∧ M.mem (frac c) x := by
  obtain ⟨s,p,l⟩ := h.between
  obtain ⟨b,v,i,j,lo,hi,k,y,m⟩ := uniform_product q u pos p
  have w := le_radius ((Times.one _).monotone k.swap (radius_self _) (radius_self _)) m
  obtain ⟨z,r⟩ := times_exists v j
  obtain ⟨d,e⟩ := times_exists (reciprocal b) v
  obtain ⟨u',g⟩ := times_exists b s
  have le := e.divide g (le_radius (e.swap.monotone r (radius_self _) w) (Times.cancel y r))
  obtain ⟨z',e'⟩ := times_exists t b
  have st := (g.increasing e'.swap l).left le
  obtain ⟨a,g'⟩ := times_exists (reciprocal t) v
  obtain ⟨c,n⟩ := times_exists t a
  have j' := Times.cancel_both g' n
  have no : ¬b.le a := fun k' => st.2
    (le_radius (e'.monotone n (radius_self _) k') j'.2)
  exact ⟨a,b,c,⟨(radius_le_total _ _).resolve_right no,no⟩,lo,n,u.upper _ _ j'.1 hi⟩

def Inflates (M : ZFCModel.{0}) (x y : M.obj) (t : Radius M) :=
  ∀ a b, Times t a b → M.mem (frac a) x → M.mem (frac b) y

theorem CutLimit.inflate (h : CutLimit M V f x) (q : Fractions M Q) (line : CutLine M Q R)
    (u : MaxFIP M X V) (m : M.Map f X R) (hx : M.mem x R) (l : Strict (unitRadius M) t) :
    Large M V (fun i => Inflates M (M.app f i) x t) := by
  by_cases pos : x = Q
  · exact ⟨X,u.top,fun _ _ _ b _ _ => pos.symm ▸ q.has b⟩
  have g := (line _).mp hx
  obtain ⟨a,b,c,k,n,y,r⟩ := scaled_window q g pos l
  obtain ⟨A,d,e⟩ := h.low u m k n
  refine ⟨A,d,?_⟩
  intro i hi s w p v
  have no : ¬s.le a := fun j => e _ hi (((line _).mp (m.2 _ (u.sub d _ hi)).1).upper _ _ j v)
  exact g.upper _ _ (y.monotone p (radius_self _) ((radius_le_total _ _).resolve_right no)) r

end IU1796.History
