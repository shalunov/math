import LocalFactor1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {s Q Z T C B : M.obj}

theorem factors_at_basis (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (cp : M.CountablePower M.K) (q : Fractions M Q) (r : Roster M M.K Q Z T)
    (c : Together M M.K Q Z T C) (b : AbelianRoster M Z B) (R : M.obj) :
    ∃ Y, M.sub Y B ∧ M.AtMost Y M.K ∧ ∀ i, M.mem i M.K →
      ∃ z, M.mem z Y ∧ FactorChoice M G.carrier G.mul G.id s R T i z := by
  obtain ⟨W,u⟩ := M.relate M.K B
    (push G.carrier (push G.mul (push G.id (push s (push R (M.env T))))))
    (fun e => FactorChoice M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 0) (e 1))
    (by apply dChoice)
  change M.Rel M.K B W (FactorChoice M G.carrier G.mul G.id s R T) at u
  obtain ⟨l,m,j⟩ := ZFCModel.select u (fun i _ => available_factor G hs ab w cp q r c b R i)
  obtain ⟨Y,x,y⟩ := count_image M.K (M.env l) (fun e => M.atPair (e 2) (e 1) (e 0))
    (by sets16410) (by sets16410) (fun _ h => ⟨_,(m.2 _ h).2,fun _ z => (map_at m z).symm⟩)
  refine ⟨Y,?_,x,fun i hi => ⟨_,(y _).mpr ⟨i,hi,(m.2 _ hi).2⟩,j _ hi⟩⟩
  intro z hz
  obtain ⟨_,_,p⟩ := (y _).mp hz
  exact (pair_domain m p).2

/-- All the local quotients of one abelian topological guest can be sent
    into one small metrizable abelian group. The selected indices form
    an actual internal set of size at most K. -/
theorem common_factor (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (cp : M.CountablePower M.K) (R : M.obj) :
    ∃ J : GroupCode M, ∃ t, MetricClass M Abelian J t ∧
      ∀ i, M.mem i M.K → ∃ f, IU16411.Good G J s t R i f := by
  obtain ⟨Q,q,size⟩ := fractions M
  obtain ⟨Z,T,_,r⟩ := metric_roster q size
  obtain ⟨C,c⟩ := Ground.simultaneous q r
  obtain ⟨B,b⟩ := abelian_roster M Z
  obtain ⟨Y,sub,small,u⟩ := factors_at_basis G hs ab w cp q r c b R
  have sb : M.sub Y Z := fun _ h => b.1 _ (sub _ h)
  have L := subfamily r sb
  obtain ⟨J,t,d,p⟩ := product_model L q
  have low := restricted_size J L p.group M.laws.K_spec.1 cp (M.refl_bound _) small
  refine ⟨J,t,⟨p.metrizable,weight_small J M.laws.K_spec.1 p.gauge low,
    restricted_abelian J L p.group (fun H e h => ((b.2 H e).mp (sub _ h)).2)⟩,?_⟩
  intro i hi
  obtain ⟨z,hz,k⟩ := u i hi
  obtain ⟨H,e,rfl,g⟩ := (r.2 _ _).mpr ⟨sb _ hz,rfl⟩
  obtain ⟨f,v⟩ := (choose_factor G H hs.toGroupTopology r.1 (sb _ hz)).mp k
  obtain ⟨_,_,emb,_⟩ := p.axes H _ _ hz g.gauge
  exact good_after G H J hs.toGroupTopology v emb

end IU1796.History
