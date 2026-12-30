import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T d a P N p : V.obj}

/-- An implication reverses polarity at its antecedent. This clause
applies to roots without a quantifier edge, including atomic roots. -/
private def emPolarPlain (V : ZFCModel.{0}) (C Fl Fr Bdy Same Opp p : V.obj) : Prop :=
  ∀ d, V.mem d C → (V.atPair Fl p d → V.mem d Opp) ∧
    (V.atPair Fr p d → V.mem d Same) ∧ ¬ V.atPair Bdy p d

/-- P and N are internal sets of positive and negative occurrences.
The same code may occur in both. A positive quantifier retains polarity
without any bound on its body. A negative quantifier needs a membership
guard and retains negative polarity in its body. -/
def sharpEMPolar (G : SharpEMDecoder V) (P N : V.obj) : Prop :=
  V.sub P G.C ∧ V.sub N G.C ∧
  (∀ p, V.mem p P → emPolarPlain V G.C G.Fl G.Fr G.Bdy P N p ∨
    ∃ d, V.mem d P ∧ V.atPair G.Bdy p d) ∧
  ∀ p, V.mem p N → emPolarPlain V G.C G.Fl G.Fr G.Bdy N P p ∨
    ∃ d, V.mem d N ∧ V.atPair G.Bdy p d ∧ sharpEMGuarded G d

def sharpEMUniversal (G : SharpEMDecoder V) (d : V.obj) : Prop :=
  ∃ P N, sharpEMPolar G P N ∧ V.mem d P

def sharpEMExistential (G : SharpEMDecoder V) (d : V.obj) : Prop :=
  ∃ P N, sharpEMPolar G P N ∧ V.mem d N

/-- Both polarities are available for every internally quantifier-free root. -/
theorem sharp_actual_em_polar_plain (G : SharpEMDecoder V)
    (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d) :
    sharpEMUniversal G d ∧ sharpEMExistential G d := by
  obtain ⟨L,lc,dl,closed⟩ := qf
  have polar : sharpEMPolar G L L := by
    have plain (p) (pl : V.mem p L) : emPolarPlain V G.C G.Fl G.Fr G.Bdy L L p :=
      fun t _ => ⟨fun l => (closed _ pl).1 t (.inl l),
        fun r => (closed _ pl).1 t (.inr r),(closed _ pl).2 t⟩
    exact ⟨lc,lc,fun _ pl => .inl (plain _ pl),fun _ pl => .inl (plain _ pl)⟩
  exact ⟨⟨L,L,polar,dl⟩,⟨L,L,polar,dl⟩⟩

/-- Adding an unbounded universal quantifier preserves the fragment,
including when the body itself already contains universal quantifiers. -/
theorem sharpEMUniversal.all {G : SharpEMDecoder V} (body : sharpEMUniversal G d)
    (pc : V.mem p G.C) (pd : V.atPair G.Bdy p d) : sharpEMUniversal G p := by
  obtain ⟨L,M,⟨lc,mc,pos,neg⟩,dl⟩ := body
  obtain ⟨U,read⟩ := V.cut G.C (push L (V.env p))
    (fun s => V.mem (s 0) (s 1) ∨ s 0 = s 2) (by int16410)
  change ∀ z, V.mem z U ↔ V.mem z G.C ∧ (V.mem z L ∨ z = p) at read
  have sub : V.sub L U := fun z zl => (read _).mpr ⟨lc _ zl,.inl zl⟩
  refine ⟨U,M,⟨fun _ h => ((read _).mp h).1,mc,?_,?_⟩,(read _).mpr ⟨pc,.inr rfl⟩⟩
  · intro z zu
    rcases ((read _).mp zu).2 with zl|rfl
    · rcases pos _ zl with plain|⟨q,ql,zq⟩
      · exact .inl (fun y yc => ⟨(plain y yc).1,
          fun r => sub _ ((plain y yc).2.1 r),(plain y yc).2.2⟩)
      · exact .inr ⟨q,sub _ ql,zq⟩
    · exact .inr ⟨d,sub _ dl,pd⟩
  · intro z zm
    exact (neg _ zm).imp_left fun plain y yc =>
      ⟨fun l => sub _ ((plain y yc).1 l),(plain y yc).2⟩

/-- Both transfer directions follow by one application of Foundation to
the internally separated set of failing decoder ranks. -/
theorem sharp_actual_em_polar (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (polar : sharpEMPolar G P N) :
    ∀ d a, V.Map a V.omega K →
      (V.mem d P → V.atPair T d a → V.atPair S d a) ∧
      (V.mem d N → V.atPair S d a → V.atPair T d a) := by
  obtain ⟨ps,ns,pos,neg⟩ := polar
  have kw := sharp_actual_em_cut_sub f g ij
  obtain ⟨_,_,_,_,_,sk⟩ := sharp_actual_em_slice_reader G f.2
  obtain ⟨_,_,_,_,_,sw⟩ := sharp_actual_em_slice_reader G g.2
  let env := push G.K (push P (push N (push E (push S (V.env T)))))
  obtain ⟨B,read⟩ := V.cut V.omega env (fun s => ∃ p u, V.atPair (s 1) p (s 0) ∧
    V.mem u (s 4) ∧ ((V.mem p (s 2) ∧ V.atPair (s 6) p u ∧ ¬ V.atPair (s 5) p u) ∨
      (V.mem p (s 3) ∧ V.atPair (s 5) p u ∧ ¬ V.atPair (s 6) p u))) (by int16410)
  change ∀ r, V.mem r B ↔ V.mem r V.omega ∧ ∃ p u, V.atPair G.K p r ∧ V.mem u E ∧
    ((V.mem p P ∧ V.atPair T p u ∧ ¬ V.atPair S p u) ∨
      (V.mem p N ∧ V.atPair S p u ∧ ¬ V.atPair T p u)) at read
  have good (p u) (um : V.Map u V.omega K) (none : ¬ V.mem (V.app G.K p) B) :
      (V.mem p P → V.atPair T p u → V.atPair S p u) ∧
      (V.mem p N → V.atPair S p u → V.atPair T p u) := by
    have ue := (sk.env _).mpr um
    constructor
    · intro pp t
      have rk := G.rank.2 _ (ps _ pp)
      exact Classical.byContradiction fun no => none
        ((read _).mpr ⟨rk.1,p,u,rk.2,ue,.inl ⟨pp,t,no⟩⟩)
    · intro pn s
      have rk := G.rank.2 _ (ns _ pn)
      exact Classical.byContradiction fun no => none
        ((read _).mpr ⟨rk.1,p,u,rk.2,ue,.inr ⟨pn,s,no⟩⟩)
  intro d a am
  apply good _ _ am
  intro bad
  obtain ⟨r,rb,min⟩ := V.laws.foundation B (nonempty_set bad)
  obtain ⟨_,p,u,pr,ue,fail⟩ := (read r).mp rb
  have pc := fail.elim (fun h => ps _ h.1) (fun h => ns _ h.1)
  have um := (sk.env _).mp ue
  have uw := sharp_em_map_widen um kw
  have near (c v) (cc : V.mem c G.C)
      (edge : V.atPair G.Fl p c ∨ V.atPair G.Fr p c ∨ V.atPair G.Bdy p c)
      (vm : V.Map v V.omega K) :=
    good c v vm (min _ (map_at G.rank pr ▸ G.decrease _ _ pc cc edge))
  rcases fail with ⟨pp,yes,no⟩|⟨pn,yes,no⟩
  · apply no
    rcases pos _ pp with plain|⟨c,cp,bd⟩
    · apply (sk.step _ _ pc um).mpr
      rcases (sw.step _ _ pc uw).mp yes with atom|⟨l,m,lc,mc,fl,fr,imp⟩|⟨⟨c,cc,bd⟩,_⟩
      · exact .inl atom
      · exact .inr (.inl ⟨l,m,lc,mc,fl,fr,fun h =>
          (near m u mc (.inr (.inl fr)) um).1 ((plain _ mc).2.1 fr)
            (imp ((near l u lc (.inl fl) um).2 ((plain _ lc).1 fl) h))⟩)
      · exact ((plain _ cc).2.2 bd).elim
    · have cc := ps _ cp
      apply (sharp_actual_em_quantifier_clause G f.2 pc cc bd um).mpr
      intro x xk
      obtain ⟨v,vm,pv⟩ := sharp_assignment_push_exists xk um
      obtain ⟨w,wm,pw,sat⟩ :=
        (sharp_actual_em_quantifier_clause G g.2 pc cc bd uw).mp yes x (kw _ xk)
      have eq := sharp_assignment_push_unique uw wm (sharp_em_map_widen vm kw) pw pv
      exact ⟨v,vm,pv,(near c v cc (.inr (.inr bd)) vm).1 cp (eq ▸ sat)⟩
  · apply no
    rcases neg _ pn with plain|⟨c,cn,bd,guard⟩
    · apply (sw.step _ _ pc uw).mpr
      rcases (sk.step _ _ pc um).mp yes with atom|⟨l,m,lc,mc,fl,fr,imp⟩|⟨⟨c,cc,bd⟩,_⟩
      · exact .inl atom
      · exact .inr (.inl ⟨l,m,lc,mc,fl,fr,fun h =>
          (near m u mc (.inr (.inl fr)) um).2 ((plain _ mc).2.1 fr)
            (imp ((near l u lc (.inl fl) um).1 ((plain _ lc).1 fl) h))⟩)
      · exact ((plain _ cc).2.2 bd).elim
    · have cc := ns _ cn
      apply Classical.byContradiction
      intro notAll
      obtain ⟨x,least⟩ := (sharp_actual_em_negative_domain G g pc cc bd uw).mpr notAll
      have xk := sharp_actual_em_guarded_return G f g ij cc guard um least
      obtain ⟨v,vm,pv,sat⟩ := (sharp_actual_em_quantifier_clause G f.2 pc cc bd um).mp yes x xk
      exact least.2.1 ⟨v,sharp_em_map_widen vm kw,pv,
        (near c v cc (.inr (.inr bd)) vm).2 cn sat⟩

theorem sharp_actual_em_universal (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (pos : sharpEMUniversal G d) (am : V.Map a V.omega K)
    (sat : V.atPair T d a) : V.atPair S d a := by
  obtain ⟨_,_,polar,dp⟩ := pos
  exact (sharp_actual_em_polar G f g ij polar d a am).1 dp sat

theorem sharp_actual_em_existential (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (neg : sharpEMExistential G d) (am : V.Map a V.omega K)
    (sat : V.atPair S d a) : V.atPair T d a := by
  obtain ⟨_,_,polar,dn⟩ := neg
  exact (sharp_actual_em_polar G f g ij polar d a am).2 dn sat

end IU13B2.Dyadic.InternalTree.Loom
