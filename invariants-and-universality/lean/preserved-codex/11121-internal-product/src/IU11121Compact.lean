import IU11121Cluster
/-! Finite subcover for every ground-coded sequence of finite-coordinate
events covering a finite-coordinate event. The bound belongs to internal ω. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def PrefixHit (V : ZFCModel.{0}) (p n r : V.obj) :=
  ∃ i e, V.mem i n ∧ V.atPair p i e ∧ V.mem r e

def Tails (V : ZFCModel.{0}) (a p ω d : V.obj) :=
  ∃ n, V.mem n ω ∧ ∀ r, V.mem r a → ¬ PrefixHit V p n r → V.mem r d

theorem prefix_sub (sub : V.sub u v) (hit : PrefixHit V p u r) : PrefixHit V p v r := by
  obtain ⟨i,e,iu,t,m⟩ := hit
  exact ⟨i,e,sub i iu,t,m⟩

theorem compact (sp : Space V j x) (target : Local V j x a) (m : V.Map p V.omega b)
    (cl : ∀ n, V.mem n V.omega → Local V j x (V.app p n))
    (cover : ∀ r, V.mem r a → ∃ n, V.mem n V.omega ∧ V.mem r (V.app p n)) :
    ∃ n, V.mem n V.omega ∧ ∀ r, V.mem r a → ∃ i, V.mem i n ∧ V.mem r (V.app p i) := by
  by_contra no
  obtain ⟨F,t⟩ := V.cut (V.power x) (push a (push p (V.env V.omega)))
    (fun s => Tails V (s 1) (s 2) (s 3) (s 0)) (by unfold Tails PrefixHit; int16410)
  have read (d) : V.mem d F ↔ V.sub d x ∧ Tails V a p V.omega d :=
    (t d).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have core : V.mem a F := (read a).mpr ⟨target.1,_,V.laws.infinity.1.1,fun _ h _ => h⟩
  have pr : Proper V x F := by
    refine ⟨(read _).mpr ⟨fun _ h => h,_,V.laws.infinity.1.1,fun _ h _ => target.1 _ h⟩,?_,?_⟩
    · intro d h
      obtain ⟨sub,n,hn,k⟩ := (read _).mp h
      refine ⟨sub,?_⟩
      by_contra bad
      refine no ⟨n,hn,fun r ra => ?_⟩
      have hit : PrefixHit V p n r := Classical.byContradiction fun neg => bad ⟨r,k r ra neg⟩
      obtain ⟨i,e,hi,q,re⟩ := hit
      exact ⟨i,hi,(map_at m q).symm ▸ re⟩
    · intro d e w hd he wx join
      obtain ⟨_,n,hn,kn⟩ := (read _).mp hd
      obtain ⟨_,l,hl,kl⟩ := (read _).mp he
      apply (read _).mpr
      rcases ord_compare (M := V) (ord_mem V.omega_ord hn) (ord_mem V.omega_ord hl) with ln|nl
      · exact ⟨wx,n,hn,fun r ra neg => join r (kn _ ra neg)
          (kl _ ra (fun hit => neg (prefix_sub (V := V) ln hit)))⟩
      · exact ⟨wx,l,hl,fun r ra neg => join r
          (kn _ ra (fun hit => neg (prefix_sub (V := V) (V.omega_ord.2.1 _ hl _ nl) hit))) (kl _ ra neg)⟩
  obtain ⟨G,fg,pf⟩ := ultra pr
  obtain ⟨r,_,ev⟩ := cluster sp pf
  obtain ⟨n,hn,rn⟩ := cover r ((ev _ target).mp (fg _ core))
  have inG := (ev _ (cl n hn)).mpr rn
  obtain ⟨d,hd⟩ := difference V.laws x (V.app p n)
  have df : V.mem d F := (read _).mpr ⟨fun z h => ((hd _).mp h).1,_,
    V.laws.infinity.1.2 _ hn,fun z za neg => (hd _).mpr ⟨target.1 _ za,fun u =>
      neg ⟨n,_,(V.mem_succ _ _).mpr (.inr rfl),(m.2 _ hn).2,u⟩⟩⟩
  exact (pf.1.2.1 V.empty (pf.1.2.2 d _ V.empty (fg _ df) inG
    (fun z h => (V.laws.empty_spec z h).elim)
    (fun z h l => (((hd _).mp h).2 l).elim))).2.elim fun z h => V.laws.empty_spec z h

theorem inc_all (m : V.Map p V.omega b) (inc : Inc V.toSets p) (hn : V.mem n V.omega)
    (hi : V.mem i n) : V.sub (V.app p i) (V.app p n) := by
  have H := V.induct (V.env p) (fun s =>
    ∀ i a d, V.mem i (s 0) → V.atPair (s 1) i a → V.atPair (s 1) (s 0) d → V.sub a d)
    (by sets16410)
  have h : ∀ t, V.mem t V.omega →
      ∀ l a d, V.mem l t → V.atPair p l a → V.atPair p t d → V.sub a d := by
    apply H
    · exact fun l _ _ e => (V.laws.empty_spec l e).elim
    intro t ht ih l a d lt la td
    change V.atPair p (V.succ t) d at td
    rw [← map_at m td]
    apply join_sub (V := V) _ (inc _ ht)
    rcases (V.mem_succ _ _).mp lt with e|rfl
    · exact ih _ _ _ e la (m.2 t ht).2
    · exact fun z hz => (map_at m la).symm ▸ hz
  exact h _ hn _ _ _ hi (m.2 i (V.omega_ord.1 _ hn _ hi)).2 (m.2 _ hn).2

theorem stabilizes (sp : Space V j x) (target : Local V j x a) (m : V.Map p V.omega b)
    (cl : ∀ n, V.mem n V.omega → Local V j x (V.app p n))
    (inc : Inc V.toSets p) (all : UnionSeq V.toSets p a) :
    ∃ n, V.mem n V.omega ∧ ∀ l, V.mem l V.omega → V.sub n l → V.app p l = a := by
  obtain ⟨n,hn,h⟩ := compact sp target m cl (fun r => (all r).mp)
  refine ⟨n,hn,fun l hl sub => V.laws.ext _ _ fun r =>
    ⟨fun k => (all r).mpr ⟨l,hl,k⟩,fun ra => ?_⟩⟩
  obtain ⟨i,hi,ri⟩ := h r ra
  exact inc_all (V := V) m inc hl (sub i hi) r ri

end IU11121.ProductSpace
