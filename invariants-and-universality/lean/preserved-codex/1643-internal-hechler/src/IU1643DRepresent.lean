import IU1643DSentences

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {X Y : Type}

def writeFn (i : X ↪ V) (j : Y ↪ V) (f : X → Y) := graph i (fun x => j (f x))

theorem write_mem (i : X ↪ V) (j : Y ↪ V) (f : X → Y) (x : X) (y : Y) :
    ZFSet.pair (i x) (j y) ∈ writeFn i j f ↔ f x = y := by
  simp only [writeFn,graph,ZFSet.mem_range,ZFSet.pair_inj,i.injective.eq_iff,j.injective.eq_iff]
  exact ⟨fun ⟨_,a,b⟩ => a ▸ b,fun e => ⟨x,rfl,e⟩⟩

theorem write_map (i : X ↪ V) (j : Y ↪ V) (f : X → Y) :
    BMap (ZFSet.range i) (ZFSet.range j) (writeFn i j f) := by
  constructor
  · intro z h
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,ZFSet.mem_range_self x,_,ZFSet.mem_range_self (f x),rfl⟩
  · intro z h
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp h
    refine ⟨_,ZFSet.mem_range_self (f x),(write_mem ..).mpr rfl,?_⟩
    intro y hy e
    obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hy
    exact congrArg j ((write_mem ..).mp e).symm

theorem read_fn {i : X ↪ V} {j : Y ↪ V} {T : V}
    (h : BMap (ZFSet.range i) (ZFSet.range j) T) : ∃ f, T = writeFn i j f := by
  have hit (x : X) : ∃ y, ZFSet.pair (i x) (j y) ∈ T := by
    obtain ⟨z,hz,e⟩ := read_map (bounded_map.mp h) (ZFSet.mem_range_self x)
    obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨u,e⟩
  choose f hf using hit
  refine ⟨f,ZFSet.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨u,hu,v,_,rfl⟩ := h.1 _ hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hu
    rw [same_value (bounded_map.mp h) (ZFSet.mem_range_self x) hz (hf x)]
    exact (write_mem ..).mpr rfl
  · intro hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact hf x

theorem tensor_range (i : X ↪ V) (j : Y ↪ V) :
    ZFSet.range (tensor i j) = spanV i j := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,rfl⟩ := ZFSet.mem_range.mp h
    exact span_mem i j x y
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := ZFSet.mem_prod.mp h
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hu
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hv
    exact ZFSet.mem_range.mpr ⟨(x,y),rfl⟩

def baseAxes := Rect (imageV ℕ) (imageV A) (imageV K)
def writeGuest (f : ℕ → A → K) := writeFn gi (encode K) (Function.uncurry f)
def writeHost (d : K × K → K) := writeFn di (encode K) d

theorem guest_map (f : ℕ → A → K) : BMap baseAxes.input baseAxes.B (writeGuest f) := by
  have h := write_map gi (encode K) (Function.uncurry f)
  rw [tensor_range] at h
  exact h

theorem host_map (d : K × K → K) : BMap baseAxes.square baseAxes.B (writeHost d) := by
  have h := write_map di (encode K) d
  rw [tensor_range] at h
  exact h

theorem read_guest {T : V} (h : BMap baseAxes.input baseAxes.B T) : ∃ f, T = writeGuest f := by
  change BMap (spanV (encode ℕ) (encode A)) (ZFSet.range (encode K)) T at h
  rw [← tensor_range] at h
  obtain ⟨f,e⟩ := read_fn h
  exact ⟨Function.curry f,e⟩

theorem read_host {T : V} (h : BMap baseAxes.square baseAxes.B T) : ∃ d, T = writeHost d := by
  change BMap (spanV (encode K) (encode K)) (ZFSet.range (encode K)) T at h
  rw [← tensor_range] at h
  exact read_fn h

theorem raw_equation (d : K × K → K) (f : ℕ → A → K) :
    ReadsAt none baseAxes (writeHost d) (writeGuest f) ↔
      ∃ a : ℕ → K, ∃ b : A → K, ∀ n x, d (a n,b x) = f n x := by
  constructor
  · rintro ⟨l,r,hl,hr,e⟩
    change BMap (ZFSet.range (encode ℕ)) (ZFSet.range (encode K)) l at hl
    change BMap (ZFSet.range (encode A)) (ZFSet.range (encode K)) r at hr
    obtain ⟨a,rfl⟩ := read_fn hl
    obtain ⟨b,rfl⟩ := read_fn hr
    refine ⟨a,b,fun n x => ?_⟩
    exact (write_mem di (encode K) d (a n,b x) (f n x)).mp
      (e _ (ZFSet.mem_range_self n) _ (ZFSet.mem_range_self x) _ (ZFSet.mem_range_self (a n))
        _ (ZFSet.mem_range_self (b x)) _ (ZFSet.mem_range_self (f n x))
        ((write_mem ..).mpr rfl) ((write_mem ..).mpr rfl)
        ((write_mem gi _ (Function.uncurry f) (n,x) (f n x)).mpr rfl))
  · rintro ⟨a,b,h⟩
    refine ⟨_,_,write_map (encode ℕ) (encode K) a,write_map (encode A) (encode K) b,?_⟩
    intro x hx y hy u hu v hv z hz l r t
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨c,rfl⟩ := ZFSet.mem_range.mp hy
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hu
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hv
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hz
    have ei := (write_mem (encode ℕ) (encode K) a n i).mp l
    have ej := (write_mem (encode A) (encode K) b c j).mp r
    have ek := (write_mem gi (encode K) (Function.uncurry f) (n,c) k).mp t
    exact (write_mem di (encode K) d (i,j) k).mpr (by rw [← ei,← ej,h];exact ek)

end
end InvariantsUniversality.FixedMoving.Decoder
