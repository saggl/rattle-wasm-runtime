-- SPDX-License-Identifier: Apache-2.0
import ProcessorCoverage
open ProcessorCoverage

example : scan Heap_code.length Heap_code = (392,99,.complete) :=
  checked_Heap_code
