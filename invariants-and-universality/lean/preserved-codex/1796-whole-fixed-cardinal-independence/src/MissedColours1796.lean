import FiniteRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {R a U W : M.obj}

def Decoder (M : ZFCModel.{0}) (R : M.obj) :=
  ∀ t u v, M.atPair R t u → M.atPair R t v → u = v

theorem missing_colour (c : M.Equinum (M.power M.omega) M.K) (d : Decoder M R)
    (ha : M.mem a M.K) (h : M.InfiniteCard a) :
    ∃ u, M.mem u (M.power M.omega) ∧
      ∀ t n, M.mem n M.omega → M.Map t n a → ¬ M.atPair R t u := by
  obtain ⟨S,s⟩ := rows_exist M a
  apply byContradiction
  intro no
  obtain ⟨p,r⟩ := M.relate (M.power M.omega) S (M.env R)
    (fun u => M.atPair (u 2) (u 1) (u 0)) (by sets16410)
  change M.Rel (M.power M.omega) S p (fun u x => M.atPair R x u) at r
  apply smaller M.laws.K_spec.1.1 ha
  refine ZFCModel.trans (sym_bound c) (ZFCModel.trans (B := S) ?_ (rows_bound h s))
  apply disjoint_codes r
  · intro u hu
    exact byContradiction fun t => no ⟨_,hu,fun x n hn m e => t ⟨x,(s _).mpr ⟨n,hn,m⟩,e⟩⟩
  exact fun _ _ _ _ _ _ e f => d _ _ _ e f

structure Avoids (M : ZFCModel.{0}) (R W U : M.obj) : Prop where
  levels : M.Map W M.omegaOne M.K
  colours : M.Map U M.omegaOne (M.power M.omega)
  ranks : ∀ x, M.mem x M.K → ∃ b, M.mem b M.omegaOne ∧ M.mem x (M.app W b)
  grows : ∀ i j, M.mem i M.omegaOne → M.mem j M.omegaOne → M.mem i j →
    M.sub (M.app W i) (M.app W j)
  misses : ∀ b t n, M.mem b M.omegaOne → M.mem n M.omega →
    M.Map t n (M.app W b) → ¬ M.atPair R t (M.app U b)

theorem avoid_decoder (c : M.Equinum (M.power M.omega) M.K) (d : Decoder M R) :
    ∃ W U, Avoids M R W U := by
  obtain ⟨W,m,is,inc,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨P,p⟩ := M.relate M.omegaOne (M.power M.omega) (push M.omega (push W (M.env R)))
    (fun s => ∃ a, M.atPair (s 3) (s 0) a ∧
      ∀ t n, M.mem n (s 2) → M.Map t n a → ¬ M.atPair (s 4) t (s 1)) (by sets16410)
  change M.Rel M.omegaOne (M.power M.omega) P (fun b u => ∃ a, M.atPair W b a ∧
    ∀ t n, M.mem n M.omega → M.Map t n a → ¬ M.atPair R t u) at p
  obtain ⟨U,g,v⟩ := ZFCModel.select p (fun b hb => by
    obtain ⟨u,hu,w⟩ := missing_colour c d (m.2 _ hb).1 (is b hb)
    exact ⟨u,hu,_,(m.2 _ hb).2,w⟩)
  refine ⟨W,U,m,g,cof,?_,?_⟩
  · exact fun i j hi hj u => (is j hj).1.1.1 _ ((inc _ _ hi hj).mp u)
  intro b t n hb hn e
  obtain ⟨a,h,w⟩ := v _ hb
  rw [map_at m h] at e
  exact w t n hn e

theorem Avoids.unread {n E f : M.obj} (e : Avoids M R W U)
    (h : Ranked M M.K M.omegaOne n E) (hn : M.mem n M.omega) (g : M.Map f M.K M.K) :
    ∃ r b, M.atPair E r b ∧ ∀ t, M.Map t n M.K →
      (∀ i, M.mem i n → M.app t i = M.app f (M.app r i)) → ¬ M.atPair R t (M.app U b) := by
  obtain ⟨D,p⟩ := M.relate M.K M.omegaOne (push W (M.env f))
    (fun s => ∃ a x, M.atPair (s 2) (s 1) a ∧ M.atPair (s 3) (s 0) x ∧ M.mem x a)
    (by sets16410)
  change M.Rel M.K M.omegaOne D (fun i b =>
    ∃ a x, M.atPair W b a ∧ M.atPair f i x ∧ M.mem x a) at p
  obtain ⟨q,m,v⟩ := ZFCModel.select p (fun _ hi => by
    obtain ⟨b,hb,z⟩ := e.ranks _ (g.2 _ hi).1
    exact ⟨_,hb,_,_,(e.levels.2 _ hb).2,(g.2 _ hi).2,z⟩)
  obtain ⟨r,b,u,z⟩ := h.high m
  obtain ⟨⟨mr,_⟩,hb⟩ := h.row u
  refine ⟨_,_,u,?_⟩
  intro t mt fwd
  apply e.misses _ t n hb hn
  refine ⟨mt.1,fun i hi => ⟨?_,(mt.2 _ hi).2⟩⟩
  have hx := (mr.2 i hi).1
  obtain ⟨a,x,ra,rx,l⟩ := v _ hx
  rw [fwd _ hi]
  apply e.grows _ _ (m.2 _ hx).1 hb (z _ hi)
  rw [map_at e.levels ra,map_at g rx]
  exact l

end IU1796.Lower
