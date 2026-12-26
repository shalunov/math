import IU841Block
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem finerGrid (h : d.Inputs K) (n m k : NatI h.zf) :
    grid h (n+m) (k * Dn h m) = grid h n k := by
  have eq : k * Dn h m * Dn h n = k * Dn h (n+m) := by
    rw [denomAdd,mul_assoc,mul_comm (Dn h m)]
  exact le_antisymm (Mass.realLe eq.le) (Mass.realLe eq.ge)

theorem finerLT (h : d.Inputs K) (nx : d.num x) (n m k : NatI h.zf) :
    dig h.zf nx.1 (n+m) < k * Dn h m ↔ dig h.zf nx.1 n < k := by
  obtain ⟨a,fa⟩ := realize h nx
  have e (i j : NatI h.zf) : dig h.zf nx.1 i < j ↔ a < grid h i j := by
    exact ⟨fun lt => lt_of_lt_of_le (fa i).2 ((gridLe _ _ _ _).mpr (NN.nextLe lt)),
      fun lt => (gridLt _ _ _ _).mp (lt_of_le_of_lt (fa i).1 lt)⟩
  rw [e,e,finerGrid]

def separated (f g n k x : M) :=
  ∃ a b i j, IU842.G f x a ∧ IU842.G g x b ∧ IU842.G a n i ∧ IU842.G b n j ∧
    IU842.e i k ∧ IU842.e k j

theorem separatedIff (h : d.Inputs K) (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (n k : NatI h.zf) (fx : ap f x y) (gx : ap g x r) :
    separated f g n.val k.val x ↔
      dig h.zf (apTyped ff.1 fx).2.1 n < k ∧ k < dig h.zf (apTyped fg.1 gx).2.1 n := by
  have a := digitAt h.zf (apTyped ff.1 fx).2.1 n
  have b := digitAt h.zf (apTyped fg.1 gx).2.1 n
  constructor
  · rintro ⟨u,v,i,j,fu,gv,ui,vj,ik,kj⟩
    obtain rfl := apUnique ff fu fx
    obtain rfl := apUnique fg gv gx
    rw [apUnique (apTyped ff.1 fx).2.1 ui a] at ik
    rw [apUnique (apTyped fg.1 gx).2.1 vj b] at kj
    exact ⟨ik,kj⟩
  · exact fun e => ⟨_,_,_,_,fx,gx,a,b,e⟩

theorem finerSeparation (h : d.Inputs K) (ff : fn (el X) d.num f)
    (fg : fn (el X) d.num g) (n k m i : NatI h.zf)
    (ki : k * Dn h m ≤ i) (ik : i < k.next * Dn h m)
    (e : separated f g n.val k.val x) :
    ¬layer X f (n+m).val i.val x ∧ layer X g (n+m).val i.val x := by
  have cp := e
  obtain ⟨a,b,_,_,fx,gx,_⟩ := cp
  have na := (apTyped ff.1 fx).2
  have nb := (apTyped fg.1 gx).2
  have ef := (separatedIff h ff fg n k fx gx).mp e
  rw [layerIff h ff _ _ fx,layerIff h fg _ _ gx]
  refine ⟨(lt_of_lt_of_le ((finerLT h na n m k).mpr ef.1) ki).not_gt,?_⟩
  exact lt_of_lt_of_le ik (le_of_not_gt (fun lt =>
    (NN.nextLe ef.2).not_gt ((finerLT h nb n m k.next).mp lt)))

theorem layerGain {w : NatI h.zf → Money h.zf}
    (l : d.law (allY X) L) (p : Layers h X L f n u) (q : Layers h X L g n w)
    (i : NatI h.zf) (sub : ∀ x, layer X f n.val i.val x → layer X g n.val i.val x)
    {S : M} (ar : ap L S r) {a : Money h.zf} (mr : matchCut d r a.val)
    (gap : ∀ x, E x S → ¬layer X f n.val i.val x ∧ layer X g n.val i.val x) :
    u i + a ≤ w i := by
  obtain ⟨_,⟨A,ea,ax⟩,mx⟩ := p.value i
  obtain ⟨_,⟨B,eb,by'⟩,my⟩ := q.value i
  obtain ⟨C,s,ec,cs,plus⟩ := l.2.2.1 _ _ _ _ ax ar (fun ⟨x,xa,xs⟩ =>
    (gap x xs).1 ((ea _).mp xa))
  obtain ⟨b,fb⟩ := realize h plus.2.2.1
  have ms : matchCut d s b.val := (matchIff h).mpr ⟨plus.2.2.1,b.ok,fb⟩
  have e : u i + a = b := Mass.ext ((zf842 h.zf).plusUnique (Mass.sum _ _)
    ((matchPlus h mx mr ms).mp plus))
  rw [e]
  exact (matchOrder h ms my).mp (lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X)
    l cs by' (fun x xc => (eb _).mpr (((ec _).mp xc).elim
      (fun xa => sub x ((ea _).mp xa)) (fun xs => (gap x xs).2))))

theorem pointLayer (h : d.Inputs K) (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (point : ∀ x a b, ap f x a → ap g x b → le a b)
    (n i : NatI h.zf) (x : M) (e : layer X f n.val i.val x) :
    layer X g n.val i.val x := by
  obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 x e.1
  obtain ⟨b,⟨nb,xb⟩,_⟩ := fg.2 x e.1
  exact (layerIff h fg _ _ xb).mpr (lt_of_lt_of_le ((layerIff h ff _ _ xa).mp e)
    (point _ _ _ xa xb _ _ _ (digitAt h.zf na.1 n) (digitAt h.zf nb.1 n)))
end
end IU841.Link
