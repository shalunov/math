import IU11121Subsets
import CohenQuotientFoundation16410

/-! Minimal support for a nonempty quotient set is dense below a
witnessing condition. Use the actual ground decision at that set. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

open IU16410.CohenRealization.BinaryNames (raw_name_minimal RawNameDescends)

theorem belongs_iff {p a b : V.obj} (hp : R.valid p) :
    Belongs V A.edges p a b ↔ InName R p a b :=
  exists_congr fun _ => and_congr (reads_iff A) (match_iff A hp)

def Minimal (V : ZFCModel.{0}) (E a p : V.obj) :=
  ∃ u, Belongs V E p u a ∧
    ∀ r w, V.atPair E r p → Reads V E r w u → ¬ Belongs V E r w a

theorem dMinimal (V : ZFCModel.{0}) (E a p : ℕ) :
    V.D (fun e => Minimal V (e E) (e a) (e p)) := by
  unfold Minimal
  apply D.some
  apply D.both (dBelongs V (E+1) (p+1) 0 (a+1))
  apply D.every
  apply D.every
  exact (D.atPair V (E+3) 1 (p+3)).imp
    ((dReads V (E+3) 1 0 2).imp (dBelongs V (E+3) 1 0 (a+3)).neg)

theorem refine_minimal {p a u : V.obj} (e : Entry R p u a) :
    ∃ q, Refines R q p ∧ Minimal V A.edges a q := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V a
  have d : V.D (fun s => ∃ q, V.atPair (s 1) q (s 2) ∧ Belongs V (s 1) q (s 0) (s 3)) := by
    apply D.some
    exact (D.atPair V 2 0 3).both (dBelongs V 2 0 1 4)
  obtain ⟨B,hB⟩ := V.cut H (push A.edges (push p (V.env a))) _ d
  have read (x : V.obj) : V.mem x B ↔ V.mem x H ∧
      ∃ q, Refines R q p ∧ Belongs V A.edges q x a :=
    (hB _).trans (and_congr_right fun _ => exists_congr fun _ => and_congr (A.edge _ _) Iff.rfl)
  have v : R.valid p := by obtain ⟨_,l,_⟩ := e; exact l.1
  have uB := (read u).mpr ⟨trans_child t m e,p,self v,(belongs_iff A v).mpr ⟨u,e,.same _ _⟩⟩
  obtain ⟨x,hx,low⟩ := raw_name_minimal t (fun _ h => ((read _).mp h).1) ⟨u,uB⟩
  obtain ⟨xH,q,l,h⟩ := (read _).mp hx
  refine ⟨q,l,x,h,?_⟩
  intro r w rq rw wa
  have E := (reads_iff A).mp rw
  apply low w ((read _).mpr ⟨trans_child t xH E,r,((A.edge _ _).mp rq).trans l,wa⟩)
  obtain ⟨k,_,e'⟩ := E
  exact ⟨V.ordered w k,V.singleton w,e',(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

include A in
theorem foundation (x : g.Domain) (nonempty : ∃ z, g.mem z x) :
    ∃ y, g.mem y x ∧ ∀ z, g.mem z y → ¬ g.mem z x := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨z,hz⟩ := nonempty
  obtain ⟨u,p,hp,e,_⟩ := (g.members _ _).mp hz
  obtain ⟨B,hB⟩ := V.cut A.carrier (push A.edges (V.env a)) _ (dMinimal V 1 2 0)
  have below (r : V.obj) (l : Refines R r p) : ∃ t, Refines R t r ∧ V.mem t B := by
    obtain ⟨t,h,k⟩ := refine_minimal A (a := a) (u := u) (p := r) ⟨p,l,e⟩
    exact ⟨t,h,(hB _).mpr ⟨(A.valid _).mpr h.1,k⟩⟩
  obtain ⟨q,hq,m⟩ := g.meet_below hp (g.ground B) below
  obtain ⟨v,mv,low⟩ := ((hB _).mp m).2
  have vm : Member R G v a := ⟨q,hq,(belongs_iff A (g.valid q hq)).mp mv⟩
  refine ⟨g.name v,vm,?_⟩
  intro y hy
  obtain ⟨w,k,hk,wk,rfl⟩ := (g.members _ _).mp hy
  intro ya
  change Member R G w a at ya
  obtain ⟨j,hj,jw⟩ := ya
  obtain ⟨r,hr,rq,rk⟩ := g.directed q hq k hk
  obtain ⟨s,_,sr,sj⟩ := g.directed r hr j hj
  exact low s w ((A.edge _ _).mpr (sr.trans rq)) ((reads_iff A).mpr ⟨k,sr.trans rk,wk⟩)
    ((belongs_iff A sr.1).mpr (jw.mono sj))

end IU11121.Extension
